-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PaddedStrip
public import ExactHubbard.RecordReverse
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Restore
variable {L n : ℕ} [NeZero L] {U : ℝ} {x y : V d L}
    {A I Y : SetOfSites d L} {f : Ensemble d L}

def buffer (d : Dim) (U : ℝ) := 2*⌈polaronR d U⌉₊ + 2

lemma buffer_le (hr : 1 ≤ polaronR d U) : (buffer d U:ℝ) + 1 ≤ 7 * polaronR d U := by
  have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ polaronR d U)
  unfold buffer
  push_cast
  linarith

lemma buffer_fits {q : ℕ} (hr : 1 ≤ polaronR d U) (h : 10 ≤ (q:ℝ)/polaronR d U) :
    buffer d U ≤ q := by
  have hh := (le_div_iff₀ (by linarith only [hr] : 0 < polaronR d U)).mp h
  exact_mod_cast (show (buffer d U:ℝ) ≤ q by linarith only [buffer_le hr,hh,hr])

lemma pad_same (hu : 0 < U) (h : Disjoint (pad (d := d) A hu).S I) (f : Ensemble d L) :
    Same I ((pad A hu).applyTo f) f := by
  intro S hs W hw
  refine run_outside _ _ _ hw.outside fun x hx hy => ?_
  exact Finset.disjoint_left.mp h (Finset.mem_toList.mp hx) (hs hy)

lemma pad_clean (hu : 0 < U) (f : Ensemble d L)
    (hx : x ∈ around (d := d) A ⌈polaronR d U⌉₊) :
    count ((pad A hu).applyTo f) x = 0 := by
  rw [count_eq,Strip.empty_eq,Strip.double_eq,pad_value A hu hx,Real.cos_pi_div_two]
  ring

lemma pad_clear_record (hu : 0 < U) {r : Recorded d L n}
    (h : ((pad A hu).applyTo f).RecordedBy r)
    (hx : x ∈ around (d := d) A ⌈polaronR d U⌉₊) :
    (projectedEnsemble r).avg (emptyOp x) = 0 := by
  rw [vacancy_eq h,Strip.empty_eq,pad_value A hu hx,Real.cos_pi_div_two]
  ring

lemma double_falls (T : Strip d L U) (f : Ensemble d L) (x : V d L) :
    (T.applyTo f).avg (doubleOp x) ≤ f.avg (doubleOp x) := by
  rw [Strip.double_eq]
  exact mul_le_of_le_one_left (avg_double _ _)
    (by linarith only [Real.sin_sq_add_cos_sq (T.θ x),sq_nonneg (Real.sin (T.θ x))])

lemma double_total_falls (T : Strip d L U) (f : Ensemble d L) (I : SetOfSites d L) :
    (T.applyTo f).avg (localDoublons I) ≤ f.avg (localDoublons I) := by
  rw [localDoublons,avg_sum,avg_sum]
  exact Finset.sum_le_sum fun x _ => double_falls T f x

lemma buffer_zone (hu : 0 < U) (hy : Y ⊆ Aᶜ) (hx : x ∈ expandTwo (d := d) Y)
    (hb : x ∈ (pad (d := d) A hu).B) : x ∈ zone (d := d) A (buffer d U) := by
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hx
  have hz' : z ∈ around (d := d) Aᶜ 0 :=
    NearSurface.mem_thicken_self (by positivity) (hy hz)
  have hc := around_two Aᶜ hz' hx
  exact NearSurface.thicken_inter_thicken_compl_subset_rim A (Finset.mem_inter.mpr
    ⟨hb,around_mono Aᶜ (by unfold buffer; omega : 0 + 2 ≤ buffer d U) hc⟩)

lemma debit_sum_local (hu : 0 < U) (hy : Y ⊆ Aᶜ) (f : Ensemble d L) :
    ∑ x ∈ expandTwo (d := d) Y, (pad A hu).debit f x ≤
      polaronR d U ^ 2 * f.avg (localDoublons (expandTwo (d := d) Y)) +
      17 * ∑ x ∈ zone (d := d) A (buffer d U), count f x := by
  have hd (x) : (pad A hu).saved f x ≤ polaronR d U ^ 2 * f.avg (doubleOp x) := by
    unfold Strip.saved
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (by linarith only [Real.sin_sq_add_cos_sq ((pad A hu).θ x),
        sq_nonneg (Real.cos ((pad A hu).θ x))])) (avg_double f x)
  simp only [Strip.debit,Finset.sum_add_distrib,← Finset.mul_sum,localDoublons,avg_sum]
  refine add_le_add (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hd x)
    (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 17))
  unfold Strip.fee
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx => buffer_zone hu hy (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    (fun _ _ _ => count_nonneg _ _)

end ExactHubbard.Join
