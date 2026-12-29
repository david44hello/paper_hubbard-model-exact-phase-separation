-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Schedule
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys NormedSpace
namespace BeforeCut
variable {d : Dim} {L N j : ℕ} [NeZero L] {U C : ℝ}

def productAt (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (j : ℕ) :=
  unitaryProduct (genAt d L U) j

def factor (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (j : ℕ) := exp (clTotal (genAt d L U j))

def starting (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :=
  LinearMap.toContinuousLinearMap (hubbardModelOp (torusGraph d.toNat L) U)

lemma start_eq (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    starting d L U = penalty d L U + clTotal (input d L U 0) := by
  rw [starting,hubbardModelOp,map_add,add_comm,clTotal,input,all_hops]
  rfl

lemma product_step (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (j : ℕ) :
    productAt d L U (j+1) = factor d L U (j+1) * productAt d L U j := rfl

namespace Room
variable (h : Room d U C N)
include h

lemma factor_unitary (L : ℕ) [NeZero L] (hj : j ≤ N) :
    factor d L U j ∈ unitary (Vec d L →L[ℂ] Vec d L) := by
  have hr := h.regular_input L (hj.trans (Nat.le_succ _))
  have ht := star_toCLM_total_eq_neg (A := genAt d L U j) (generator_skew hr.symm)
  unfold factor clTotal
  simpa only [Complex.ofReal_one,one_smul] using exp_ofReal_smul_mem_unitary ht 1

lemma product_unitary (L : ℕ) [NeZero L] (hj : j ≤ N) :
    productAt d L U j ∈ unitary (Vec d L →L[ℂ] Vec d L) := by
  induction j with
  | zero => exact h.factor_unitary L hj
  | succ j ih =>
    rw [product_step]
    exact (unitary _).mul_mem (h.factor_unitary L hj) (ih (by omega))

lemma factor_action (L : ℕ) [NeZero L] (hj : j ≤ N) :
    factor d L U j * (penalty d L U + clTotal (input d L U j)) =
      (penalty d L U + clTotal (after d L U j)) * factor d L U j := by
  obtain ⟨h₀,h₁,hr⟩ := h.valid_step L hj
  have hs := (h.regular_input L (hj.trans (Nat.le_succ _))).support
  have he := rotation_identity h.positive hs h₀ h₁ hr
  rw [input_rotate,← he]
  let T := clTotal (generator U (input d L U j))
  have hi : exp (-T) * exp T = 1 := by
    let +nondep : NormedAlgebra ℚ (Vec d L →L[ℂ] Vec d L) := .restrictScalars ℚ ℂ _
    let : CompleteSpace (Vec d L →L[ℂ] Vec d L) := clm_complete (Vec d L)
    rw [← exp_add_of_commute (Commute.refl T).neg_left,neg_add_cancel,exp_zero]
  unfold factor genAt
  rw [mul_assoc (_ * _),hi,mul_one]

theorem product_action (L : ℕ) [NeZero L] (hj : j ≤ N) :
    productAt d L U j * starting d L U =
      (penalty d L U + clTotal (after d L U j)) * productAt d L U j := by
  induction j with
  | zero =>
    rw [start_eq]
    exact h.factor_action L hj
  | succ j ih =>
    rw [product_step,mul_assoc,ih (by omega),← mul_assoc]
    have he := h.factor_action L hj
    rw [input] at he
    rw [he,mul_assoc]

end Room
end BeforeCut

end FixedU
