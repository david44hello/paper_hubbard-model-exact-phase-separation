-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.FiniteRange
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L r n : ℕ} [NeZero L] {U c C κ : ℝ} {A B : Family d L}
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}

lemma Dressed.split (hd : Dressed Y A B U c C κ n) (r : ℕ) (ψ : Vec d L) :
    Y (hubbardModelOp (torusGraph d.toNat L) U ψ) - (cutRotation Y A r).K U (Y ψ) =
      total (tail r A) (Y ψ) + total B (Y ψ) := by
  have he := LinearMap.congr_fun hd.rotation (Y ψ)
  change Y (hubbardModelOp (torusGraph d.toNat L) U (Y.symm (Y ψ))) = _ at he
  rw [Y.symm_apply_apply,← keep_add_tail r A] at he
  rw [he,Rotation.K]
  simp only [cutRotation,LinearMap.add_apply]
  abel

theorem Dressed.residual (hd : Dressed Y A B U c C κ n) (hk : 0 ≤ κ)
    (hsmall : ((2:ℝ)/3)^n + C * Real.exp (-(κ * (r:ℝ))) ≤ remainder U) :
    (cutRotation Y A r).Residual U := by
  intro ψ
  change ‖Y _ - (cutRotation Y A r).K U (Y ψ)‖ ≤ _
  rw [hd.split]
  have h1 := tail_onorm r hd.bounded hk
  have h2 := total_onorm (Local.zero hd.terms.2.1) hd.offSmall hk
  have apply_bound (T : Op d L) (a : ℝ) (ht : onorm (d := d) T ≤ a) :
      ‖T (Y ψ)‖ ≤ a * ‖ψ‖ := by
    have hv := (LinearMap.toContinuousLinearMap T).le_opNorm (Y ψ)
    rw [Y.norm_map] at hv
    exact hv.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add (apply_bound _ _ h1)
    (apply_bound _ _ h2)).trans ?_)
  rw [← add_mul,← mul_add,add_comm (C * _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _))
    (norm_nonneg _)

lemma Dressed.preserves (hd : Dressed Y A B U c C κ n) (r : ℕ) :
    (cutRotation Y A r).Preserves :=
  fun h _ ψ => hd.conserves (torusSites d L - h) ψ

end BeforeCut

end FixedU
