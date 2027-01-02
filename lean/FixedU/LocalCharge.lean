-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ContourWindow
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] {C U ν : ℝ} {B : Rotation d L}

/-- The remaining charge estimate concerns a single site, uniformly in
the site and volume. Centering and the cube sum follow by linearity. -/
def SiteMotion (B : Rotation d L) (U C : ℝ) : Prop :=
  ∀ x : V d L, ∀ y : Vec d L,
    ‖B.Y.symm (siteNumber x y) - siteNumber x (B.Y.symm y)‖ ≤ C / U * ‖y‖

lemma centered_vector (q : ℕ) (z : V d L) (u : ℝ) (y : Vec d L) :
    diagOp (centered (d := d) q z u) y =
      ((((cube q z).card : ℝ) - u : ℝ) : ℂ) • y - localElectrons (cube q z) y := by
  ext X
  rw [diag_apply,PiLp.sub_apply,PiLp.smul_apply,localElectrons_apply,smul_eq_mul]
  unfold centered missing
  push_cast
  ring

theorem SiteMotion.cube_bound (hs : SiteMotion B U C) (q : ℕ) (hq : q ≤ L)
    (z : V d L) (u : ℝ) (y : Vec d L) :
    ‖B.Y.symm (diagOp (centered (d := d) q z u) y) -
      diagOp (centered (d := d) q z u) (B.Y.symm y)‖ ≤ C/U * (q:ℝ)^d.toNat * ‖y‖ := by
  rw [centered_vector, centered_vector, map_sub,map_smul,sub_sub_sub_cancel_left,
    norm_sub_rev,localElectrons,LinearMap.sum_apply,LinearMap.sum_apply,map_sum,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hs x y).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,cube_card q hq]
  push_cast
  ring

/-- The common finite-volume construction needed for energy and space. -/
def RotationLaw (d : Dim) : Prop :=
  ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∃ Z : Perturbation d, Z.Admissible (exchangeJ U) C₀ (C * (Real.log U ^ 4 / U)) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ B : Rotation d L, Physical B Z U C ∧ SiteMotion B U C

theorem RotationLaw.physical (h : RotationLaw d) : PhysicalLaw d := by
  obtain ⟨C₀,C,h₀,hC,h⟩ := h
  refine ⟨C₀,C,h₀,hC,?_⟩
  filter_upwards [h] with U hu
  obtain ⟨Z,hZ,hb⟩ := hu
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hb] with L hL
  intro inst ht
  obtain ⟨B,hp,_⟩ := hL ht
  exact ⟨B,hp⟩

theorem slope_nonneg_at_top (d : Dim) (hn : 0 < ν) (hn' : ν < 1) :
    ∀ᶠ U : ℝ in atTop, ∀ m, GoodSlope d ν U m → 0 ≤ m := by
  let c := (1 - ν) * rhoStarConst d
  have hc : 0 < c := mul_pos (sub_pos.mpr hn') (Sec1.rhoStarConst_pos d)
  have hc' : c ≤ rhoStarConst d :=
    mul_le_of_le_one_left (Sec1.rhoStarConst_pos d).le (by linarith)
  have hk := Sec1.kappaConst_pos d
  have hq : 0 < kappaConst d / 4 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),rare_error (mul_pos hq hc),
    small_exchange.eventually (subcritical_test d hc hc' hq)] with U hp ht h
  intro m hm
  let J := exchangeJ U
  have hj : 0 < J := div_pos (by norm_num) hp
  have hU : 4/J = U := exchange_of_inverse U
  change |hubEnergy d (4/J) (c * J ^ densExp d) - kappaConst d * c * J| ≤
    2 * (kappaConst d/4) * c * J at h
  rw [hU] at h
  have herr := (hm (c * J ^ densExp d) ⟨by positivity, le_rfl⟩).trans ht
  apply nonneg_of_mul_nonneg_left _ (show 0 < c * J ^ densExp d by positivity)
  change |hubEnergy d U _ - m * _| ≤ kappaConst d/4 * c * J at herr
  linarith only [(abs_le.mp h).1, (abs_le.mp herr).2, mul_pos (mul_pos hk hc) hj]

end FixedU
