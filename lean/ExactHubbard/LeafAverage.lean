-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LeafMass
public import ExactHubbard.Balance
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

lemma norm_localized (U b c₅ : ℝ) (s : G.Record) (ψ : Vec d L) (X : Occupation d L) :
    ‖G.localized U b c₅ s ψ X‖^2 = G.amplitude U b c₅ s X ^ 2 * ‖ψ X‖^2 := by
  simp [localized,weighted,mul_pow]

/-- A pointwise lower bound on low volume plus a multiple of the
contour cost survives the entire measurement tree. -/
theorem average_floor (U b c₅ : ℝ) (ψ : Vec d L) (hn : ‖ψ‖ = 1)
    (B C : ℝ) (hB : 0 ≤ B)
    (h : ∀ s ∈ G.leaves, ∀ X : Occupation d L, ψ X ≠ 0 → G.amplitude U b c₅ s X ≠ 0 →
      B ≤ G.lowVolume U s + C * G.pay U s X (G.centers 0)) :
    B ≤ G.expectedLow U b c₅ ψ + C * G.expectedPay U b c₅ ψ := by
  have hmass : 1 ≤ ∑ s ∈ G.leaves, ‖G.localized U b c₅ s ψ‖^2 := by
    simp_rw [PiLp.norm_sq_eq_of_L2,norm_localized]
    rw [Finset.sum_comm]
    calc
      1 = ‖ψ‖^2 := by rw [hn,one_pow]
      _ ≤ _ := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun X _ => ?_
        rw [← Finset.sum_mul]
        exact le_mul_of_one_le_left (sq_nonneg _) (G.amplitude_cover U b c₅ X)
  apply le_trans (le_mul_of_one_le_right hB hmass)
  rw [expectedLow,expectedPay,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [payment,PiLp.norm_sq_eq_of_L2,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [norm_localized]
  by_cases hp : ψ X = 0
  · simp [hp]
  by_cases hx : G.amplitude U b c₅ s X = 0
  · simp [hx]
  apply (mul_le_mul_of_nonneg_right (h s hs X hp hx)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq
  ring

end Layout

end ExactHubbard
