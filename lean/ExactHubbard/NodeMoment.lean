-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.OscBound
public import ExactHubbard.RemovalSum
public import FixedU.ZPackBounds
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {Z : Interaction d} {U b c C C₀ ε κ S : ℝ} {i : ℕ}

def tailCost (C : ℝ) : Prop :=
  0 < C ∧ ∀ κ s : ℝ, 0 ≤ κ → 0 ≤ s → s ≤ (κ*s)^2 →
    s^4 * Real.exp (κ*s/2) ≤ C * Real.exp (κ*s)

def rateOK (d : Dim) (U S : ℝ) : Prop :=
  1 ≤ polaronR d U ∧ rate d U ∈ Set.Ioc (0:ℝ) 1 ∧
    ∀ s : ℝ, Real.sqrt (polaronR d U) ≤ s →
      largeFactor d S ≤ rate d U ^ 6 * s ∧ s ≤ (rate d U * s)^2

def penalty (d : Dim) (C : ℝ) := Real.exp (2*motion d) + C

def nodeConst (d : Dim) (C C₀ : ℝ) := penalty d C * (128 * shortFactor d C₀ + 1)

lemma penalty_pos (d : Dim) (hC : tailCost C) : 0 < penalty d C :=
  add_pos (Real.exp_pos _) hC.1

lemma nodeConst_pos (d : Dim) (hC : tailCost C) (hc : 0 < C₀) :
    0 < nodeConst d C C₀ := mul_pos (penalty_pos d hC) (by unfold shortFactor; positivity)

lemma surcharge_bound (hC : tailCost C) (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i) (ht : G.scale U 0 ≤ S+1)
    (hr : rateOK d U S) {s : ℝ} (hs : 0 ≤ s) :
    G.surcharge U b c i s ≤ penalty d C * (s^4 + Real.exp (rate d U * s)) := by
  rcases le_total s (Real.sqrt (polaronR d U)) with h|h
  · have hp : Real.exp (2*G.expLoss U b c i s) ≤ penalty d C :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (G.loss_small hu hb hc h₁ hs h) (by norm_num))).trans (le_add_of_nonneg_right hC.1.le)
    rw [surcharge,mul_comm]
    exact mul_le_mul hp (le_add_of_nonneg_right (Real.exp_pos _).le)
      (by positivity) (penalty_pos d hC).le
  · obtain ⟨hk,hp⟩ := hr.2.2 s h
    have h₀ := hr.2.1.1.le
    have hm := G.loss_large hu hb hc h₁ hs ht h₀ hk
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm)
      (pow_nonneg hs 4)).trans ((hC.2 _ _ h₀ hs hp).trans
      (mul_le_mul (le_add_of_nonneg_left (Real.exp_pos _).le) (le_add_of_nonneg_left
        (by positivity)) (Real.exp_pos _).le (penalty_pos d hC).le))

lemma node_moment (hC : tailCost C) (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i) (ht : G.scale U 0 ≤ S+1)
    (hr : rateOK d U S) (hc₀ : 0 < C₀) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hA : Z.BoundsAt U C₀ ε L) (x : V d L) :
    (∑ T : SetOfSites d L, if x ∈ T then onorm (d := d) (Z.term L T) *
      G.surcharge U b c i T.card else 0) ≤ nodeConst d C C₀ * exchangeJ U := by
  let w := fun T : SetOfSites d L => (T.card:ℝ)^4 + Real.exp (rate d U * T.card)
  let A := restrict Z.short L
  let B := restrict Z.tail L
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hp := penalty_pos d hC
  have ha := Remove.short_moment hA hj hc₀.le x
  have hh := hA.2.2.2 x
  have hs (T : SetOfSites d L) : onorm (d := d) (A T) * w T ≤ 128*onorm (d := d) (A T) := by
    by_cases hT : 3 < T.card
    · have hz : A T = 0 := (hA.2.2.1 T).1 hT
      simp [hz,onorm]
    have h3 : (T.card:ℝ) ≤ 3 := by exact_mod_cast le_of_not_gt hT
    have he := Real.exp_le_exp.mpr (show rate d U * T.card ≤ 3 from
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hr.2.1.2).trans h3)
    have he' : Real.exp 3 ≤ 27 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 3 by
        linarith only [Real.exp_one_lt_d9]) 3
      rw [← Real.exp_nat_mul] at h
      norm_num at h
      exact h
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (onorm_nonneg _)
    unfold w
    linarith only [he,he',pow_le_pow_left₀ (Nat.cast_nonneg _) h3 4]
  have hright := add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 128))
    (hh.trans (mul_le_of_le_one_left hj.le hε.2))
  apply le_trans _ ((mul_le_mul_of_nonneg_left hright hp.le).trans_eq
    (show penalty d C * (128 * (shortFactor d C₀ * exchangeJ U) + exchangeJ U) =
      nodeConst d C C₀ * exchangeJ U by unfold nodeConst; ring))
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  split
  · have hm := G.surcharge_bound hC hu hb hc h₁ ht hr (Nat.cast_nonneg T.card)
    have hn : 0 ≤ G.surcharge U b c i T.card := by unfold surcharge; positivity
    refine (mul_le_mul (onorm_add_le (A T) (B T)) hm hn (add_nonneg
      (onorm_nonneg _) (onorm_nonneg _))).trans ?_
    change (_ + _) * (penalty d C * w T) ≤ penalty d C * (128*onorm (d := d) (A T) +
      w T * onorm (d := d) (B T))
    linarith only [mul_le_mul_of_nonneg_left (hs T) hp.le]
  · simp

end ExactHubbard.Layout
