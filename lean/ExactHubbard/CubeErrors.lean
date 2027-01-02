-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ConditionedCount
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb
variable {b x y e T : ℝ}

def labelPenalty (b : ℝ) := 1 + 432/b

lemma penalty_large (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) :
    1 ≤ 216/b := by
  rw [le_div_iff₀ hb.1]
  linarith only [hb.2]

/-- After truncation a mixed or high label pays in full unless its
occupation error exceeds b/72. In the latter case either the truncated
occupation is still high, or the missed weight is at most three. -/
lemma mixed_point (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (he : 0 ≤ e)
    (hxy : y ≤ x) (hT : 0 ≤ T)
    (h : (b/8 ≤ x ∧ x ≤ 1-3*b/4+e) ∨ 2+3*b/4 ≤ x)
    (hprice : ((b/9 ≤ y ∧ y ≤ 1-b/2) ∨ 2 ≤ y) → 1+y ≤ T) :
    1+x ≤ T + 432/b * (x-y+e) := by
  have hδ : 0 ≤ x-y+e := by linarith
  have h₁ := le_mul_of_one_le_left hδ (penalty_large hb)
  have hl : 432/b * (x-y+e) = 216/b * (x-y+e) + 216/b * (x-y+e) := by ring
  rw [hl]
  by_cases hh : (b/9 ≤ y ∧ y ≤ 1-b/2) ∨ 2 ≤ y
  · linarith only [h₁,hδ,he,hprice hh]
  have hy : y < 2 := lt_of_not_ge fun h' => hh (Or.inr h')
  have hd : b/72 ≤ x-y+e := by
    by_contra! hsmall
    rcases h with ⟨h₃,h₄⟩|h₃
    · exact hh (Or.inl ⟨by linarith only [hsmall,he,h₃],
        by linarith only [hsmall,h₄,hxy,hb.1]⟩)
    · linarith only [hsmall,hy,h₃,he,hb.1]
  have hlo : 3 ≤ 216/b * (x-y+e) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb.1]
    linarith only [hd]
  have h' : 1+x ≤ 3+(x-y+e) := by linarith
  linarith only [hT,hlo,h₁,h']

lemma neighbor_point (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (he : 0 ≤ e)
    (hx : 1-b ≤ x) (hxy : y ≤ x) (hT : 0 ≤ T) {z : ℝ} (hz : z ≤ b/6+e)
    (hprice : 1-2*b ≤ y → z ≤ b/3 → 1 ≤ T) :
    1 ≤ T + 216/b * (x-y+e) := by
  by_cases hh : x-y+e ≤ b/6
  · exact (hprice (by linarith only [hx,hh,he,hb.1]) (by linarith only [hz,hh,hxy])).trans
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans (penalty_large hb))
        (by linarith only [he,hxy])))
  refine (le_trans ?_ (le_add_of_nonneg_left hT))
  rw [div_mul_eq_mul_div,le_div_iff₀ hb.1]
  linarith only [hh,hb.1]

end ExactHubbard.Layout
