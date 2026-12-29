-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Grad
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
namespace Grad
variable {d : Dim} {L : ℕ} [NeZero L]

def factor (j : ℕ) : ℝ := ((j:ℝ)^4+1)*((2:ℝ)/3)^j

lemma factor_nn (j : ℕ) : 0 ≤ factor j := by unfold factor; positivity

lemma summable : Summable factor := by
  have h : ‖(2:ℝ)/3‖ < 1 := by norm_num
  have hs := summable_pow_mul_geometric_of_norm_lt_one 4 h
  have ht := summable_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)/3) (by norm_num)
  unfold factor
  simpa only [add_mul,one_mul] using hs.add ht

def constant (c C : ℝ) := 1536*C/c^4 * ((∑' j, factor j)+1)

lemma constant_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) : 0 < constant c C :=
  mul_pos (by positivity) (add_pos_of_nonneg_of_pos (tsum_nonneg factor_nn) zero_lt_one)

lemma growth_bound {c κ : ℝ} {j : ℕ} (hc : 0 < c)
    (hk : c / Real.log (j+2) ≤ κ) :
    24 / κ^4 ≤ 384 * ((j:ℝ)^4 + 1) / c^4 := by
  have h0 := Nat.cast_nonneg (α := ℝ) j
  have hl : 0 < Real.log (j+2) := Real.log_pos (by linarith)
  have ht : Real.log (j+2) ≤ (j:ℝ)+1 := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < (j:ℝ)+2 by positivity)]
  have hg : ((j:ℝ)+1)^4 ≤ 16*((j:ℝ)^4+1) := by
    by_cases hs : (j:ℝ) ≤ 1
    · have h := pow_le_pow_left₀ (by positivity) (show (j:ℝ)+1 ≤ 2 by linarith) 4
      linarith [show 0 ≤ (j:ℝ)^4 by positivity]
    · have h := pow_le_pow_left₀ (by positivity) (show (j:ℝ)+1 ≤ 2*j by linarith) 4
      rw [mul_pow] at h
      linarith
  have hk' := pow_le_pow_left₀ (div_pos hc hl).le hk 4
  refine (div_le_div_of_nonneg_left (by norm_num) (pow_pos (div_pos hc hl) 4) hk').trans ?_
  rw [div_pow,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [(pow_le_pow_left₀ hl.le ht 4).trans hg])
    (by positivity)

theorem smooth_bound {c C U : ℝ} {n : ℕ} {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}
    (hc : 0 < c) (hC : 0 < C) (hU : 0 < U) (hY : Generators Y U c C n)
    {χ : V d L → ℝ} {Δ : ℝ} (hd : 0 ≤ Δ)
    (h : ∀ x y, (torusGraph d.toNat L).Adj x y → |χ x - χ y| ≤ Δ) :
    onorm (d := d) (conjugate Y (smoothCharge χ) - smoothCharge χ) ≤
      constant c C / U * Δ * (variationSet χ).card := by
  let T := LinearMap.toContinuousLinearMap (smoothCharge χ)
  let B := Y.toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm : onorm (d := d) (conjugate Y (smoothCharge χ) - smoothCharge χ) ≤
      ‖B*T-T*B‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    have hys := (B*T-T*B).le_opNorm (Y.symm x)
    rw [Y.symm.norm_map] at hys
    change ‖Y (smoothCharge χ (Y.symm x)) - smoothCharge χ (Y (Y.symm x))‖ ≤ _ at hys
    rw [Y.apply_symm_apply] at hys
    exact hys
  obtain ⟨A,κ,_,hy,hg⟩ := hY
  apply hnorm.trans
  unfold B
  rw [hy]
  have ha := norm_unitaryProduct_commutator_le (A := A) (n := n)
    (fun j hj => (hg j hj).2.2.1) T
  let P := 1536*C/c^4 / U * Δ * (variationSet χ).card
  have hP : 0 ≤ P := by unfold P; positivity
  refine ha.trans (le_trans (b := ∑ j ∈ Finset.range (n+1), P * factor j) ?_ ?_)
  · apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hloc,_,_,hk,hw⟩ := hg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hlog : 0 < Real.log ((j:ℝ)+2) := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    have hh := gradient (A j) hloc hw ((div_pos hc hlog).trans_le hk) h hd
    unfold onorm comm at hh
    rw [map_sub,toCLM_mul,toCLM_mul] at hh
    apply hh.trans
    have hi := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (growth_bound hc hk)
          (by positivity : 0 ≤ C/U * ((2:ℝ)/3)^j))
        (Nat.cast_nonneg (α := ℝ) (variationSet χ).card))
      (by positivity : 0 ≤ 4*Δ)
    apply hi.trans_eq
    unfold P factor
    ring
  · rw [← Finset.mul_sum]
    have ht := summable.sum_le_tsum (Finset.range (n+1)) (fun j _ => factor_nn j)
    apply (mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right zero_le_one)) hP).trans_eq
    unfold P constant
    ring

theorem rotation_control {c C U κ : ℝ} {n : ℕ} {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}
    {A B : Family d L} (hc : 0 < c) (hC : 0 < C) (hU : 0 < U)
    (hY : Dressed Y A B U c C κ n) : RotationControl (d := d) Y U (constant c C) :=
  ⟨hY.conserves,hY.translates,fun _ _ hd _ h => smooth_bound hc hC hU hY.generators hd h⟩

end Grad

end ExactHubbard
