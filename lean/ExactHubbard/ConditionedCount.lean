-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.VacancyWidth
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c₅ : ℝ} {a x : V d L} {ψ : Vec d L} {P : Recorded d L n}
    {g : TJConf (V d L) → ℝ}
variable {ι : Type} [Fintype ι] {ν : Law ι} {raw : ι → ℝ}

/-- The distribution seen through a smooth counting function is the
original one. The conditional means themselves belong to the raw pair. -/
structure ConditionedCount (U : ℝ) (a : V d L) (ψ : Vec d L)
    (ν : Law ι) (raw : ι → ℝ) where
  post : ι → Law (Region d L)
  count : ∀ i, raw i = (post i).mean (G.relativeCount U a)
  preserved : ∀ w : ℝ → ℝ,
    ν.mean (fun i => (post i).mean (fun Y => w (G.relativeCount U a Y))) =
      ∑ X, ‖ψ X‖^2 * w (G.relativeCount U a (vacant (d := d) X))

namespace ConditionedCount
variable {G}
    (H : G.ConditionedCount U a ψ ν raw)
include H

lemma mean_eq :
    ν.mean raw = ∑ X, ‖ψ X‖^2 * G.relativeCount U a (vacant (d := d) X) := by
  rw [funext H.count]
  exact H.preserved id

lemma lower (hu : 0 < U) (ha : a ∈ G.centers 0) {c : ℝ}
    (h : ∀ X, ψ X ≠ 0 → c ≤ G.u U X 0 a) {i : ι} (hi : 0 < ν.weight i) :
    c ≤ raw i := by
  let w := fun v : ℝ => max 0 (c-v)
  let Z := fun i => (H.post i).mean (fun Y => w (G.relativeCount U a Y))
  have hz : ν.mean Z = 0 := by
    refine (H.preserved w).trans (Finset.sum_eq_zero fun X _ => ?_)
    by_cases he : ψ X = 0
    · simp [he]
    have hc := (h X he).trans (le_add_of_nonneg_right (G.relative_nn hu a (FixedU.doublons (d := d) X)))
    rw [← G.occupancy_split hu ha X] at hc
    simp only [w,max_eq_left (sub_nonpos.mpr hc),mul_zero]
  have hi' : ν.weight i * Z i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun j => ν.weight j * Z j)
      (fun j _ => mul_nonneg (ν.nonnegative _) (Finset.sum_nonneg fun Y _ =>
        mul_nonneg ((H.post j).nonnegative _) (le_max_left _ _)))).mp hz i (Finset.mem_univ i)
  have hh : (H.post i).mean (fun Y => c - G.relativeCount U a Y) ≤ Z i :=
    (H.post i).mean_le fun _ _ => le_max_right _ _
  have he : Z i = 0 := (mul_eq_zero.mp hi').resolve_left hi.ne'
  rw [H.count i,← sub_nonpos]
  refine le_trans (le_of_eq ?_) (hh.trans_eq he)
  rw [← (H.post i).mean_const c]
  simp only [Law.mean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Law.total,one_mul]

lemma upper (hu : 0 < U) (ha : a ∈ G.centers 0) {c : ℝ}
    (h : ∀ X, ψ X ≠ 0 → G.u U X 0 a ≤ c) :
    ν.mean (fun i => max 0 (raw i-c)) ≤ G.doubleFraction U a ψ := by
  let w := fun v : ℝ => max 0 (v-c)
  have hw (i : ι) :
      max 0 (raw i-c) ≤ (H.post i).mean (fun Y => w (G.relativeCount U a Y)) := by
    refine max_le (Finset.sum_nonneg fun Y _ =>
      mul_nonneg ((H.post i).nonnegative _) (le_max_left _ _)) ?_
    have hh := (H.post i).mean_le (f := fun Y => G.relativeCount U a Y-c)
      (g := fun Y => w (G.relativeCount U a Y)) (fun _ _ => le_max_right _ _)
    rw [H.count i]
    simp only [Law.mean,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,Law.total,one_mul] at hh
    exact hh
  refine (ν.mean_le (fun i _ => hw i)).trans ((H.preserved w).trans_le ?_)
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases he : ψ X = 0
  · simp [he]
  refine mul_le_mul_of_nonneg_left (max_le (G.relative_nn hu a _) ?_) (sq_nonneg _)
  rw [G.occupancy_split hu ha X]
  linarith only [h X he]

lemma absolute (hu : 0 < U) (ha : a ∈ G.centers 0) :
    ∑ X, ‖ψ X‖^2 * |G.u U X 0 a| ≤ ν.mean raw + G.doubleFraction U a ψ := by
  rw [H.mean_eq,doubleFraction,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (sq_nonneg _)
  · linarith only [G.occupancy_split hu ha X,G.relative_nn hu a (vacant (d := d) X)]
  · linarith only [G.occupancy_split hu ha X,G.relative_nn hu a (FixedU.doublons (d := d) X)]

end ConditionedCount

end ExactHubbard.Layout
