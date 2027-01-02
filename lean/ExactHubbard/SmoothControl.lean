-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Spatial
public import ExactHubbard.Grad
public import ExactHubbard.CountCharge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

/-- The singleton charge acts diagonally by the signed missing
electron count, including minus one for a doublon. -/
lemma chargeOp_singleton_apply (x : V d L) (y : Vec d L) (X : Occupation d L) :
    chargeOp (d := d) {x} y X = (missing (d := d) {x} X : ℂ) * y X := by
  rw [Grad.single_charge (d := d), LinearMap.sub_apply, Module.End.one_apply,
    PiLp.sub_apply, siteNumber_apply, siteOcc, Finset.sum_boole,
    Layout.missing_site (d := d), Finset.sum_boole, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast, sub_mul, one_mul]

/-- The smooth counting observable is the weighted charge operator
with the scalar center subtracted. -/
lemma smooth_vector (χ : V d L → ℝ) (u : ℝ) (y : Vec d L) :
    diagOp (smooth (d := d) χ u) y = smoothCharge (d := d) χ y - (u:ℂ) • y := by
  ext X
  rw [diag_apply, smooth, Complex.ofReal_sub, Complex.ofReal_sum, sub_mul,
    Finset.sum_mul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    smoothCharge, end_sum_apply]
  simp only [Complex.ofReal_mul, LinearMap.smul_apply, PiLp.smul_apply,
    smul_eq_mul, chargeOp_singleton_apply (d := d), mul_assoc]

lemma diagOp_smooth (χ : V d L → ℝ) (u : ℝ) :
    diagOp (smooth (d := d) χ u) = LinearMap.toContinuousLinearMap
      (smoothCharge (d := d) χ - (u:ℂ) • (1 : Op d L)) := by
  apply ContinuousLinearMap.ext
  intro y
  exact smooth_vector (d := d) χ u y

/-- Section 9, Step 3. The rotation estimate for the smooth charge
gives the commutator bound for the inverse rotation, uniformly in the
center of the counting window. -/
theorem RotationControl.smooth_bound {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} {U C : ℝ}
    (hY : RotationControl (d := d) Y U C) {χ : V d L → ℝ} {Δ : ℝ}
    (hd : 0 ≤ Δ) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (hΔ : ∀ x y, (torusGraph d.toNat L).Adj x y → |χ x - χ y| ≤ Δ)
    (u : ℝ) :
    ∀ y : Vec d L, ‖Y.symm (diagOp (smooth (d := d) χ u) y) -
      diagOp (smooth (d := d) χ u) (Y.symm y)‖ ≤
        (C/U * Δ * (variationSet χ).card) * ‖y‖ := by
  intro y
  rw [smooth_vector (d := d), smooth_vector (d := d), map_sub, map_smul,
    sub_sub_sub_cancel_right]
  let A := smoothCharge (d := d) χ
  rw [← Y.norm_map (Y.symm (A y) - A (Y.symm y)), map_sub,
    Y.apply_symm_apply, norm_sub_rev]
  change ‖(conjugate Y A - A) y‖ ≤ _
  exact ((LinearMap.toContinuousLinearMap (conjugate Y A - A)).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right (hY.2.2 χ Δ hd hχ hΔ) (norm_nonneg y))

end ExactHubbard
