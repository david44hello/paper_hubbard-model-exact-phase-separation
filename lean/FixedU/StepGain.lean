-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RotationTail
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {U κ κ' C v : ℝ} {A : Family d L}

lemma diagonal_error (κ : ℝ) (A B : Family d L) :
    weight κ (diag B - diag A) ≤ weight κ (B-diag A) := by
  have he : diag B - diag A = diag (B - diag A) := by rw [map_sub,diag_diag]
  rw [he]
  exact diag_bound _ _

lemma off_error (κ : ℝ) (A B : Family d L) :
    weight κ (high B) ≤ 2 * weight κ (B-diag A) := by
  have he : high B = high (B-diag A) := by
    rw [high,high,map_sub,diag_diag]
    abel
  rw [he]
  exact high_bound _ _

lemma scale_step (hu : 0 < U) (hC : 1 ≤ C) (hκ : κ' < κ)
    (hgap : 4096 * C ≤ U * (κ-κ')) (hv : weight κ (high A) ≤ v) (hv' : v ≤ 1) :
    stepRate κ κ' U A ≤ v / (128*C) ∧ stepRate κ κ' U A ≤ 1/2 := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hv0 := (weight_nn _ _).trans hv
  have h : stepRate κ κ' U A ≤ v / (128*C) := by
    refine (step_ratio hu hκ A).trans ?_
    rw [div_le_div_iff₀ (mul_pos hu (sub_pos.mpr hκ)) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hgap hv0,mul_le_mul_of_nonneg_right hv hc.le]
  exact ⟨h,h.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))⟩

lemma rotation_gain (hu : 0 < U) (hC : 1 ≤ C) (h0 : 0 ≤ κ') (hκ : κ' < κ)
    (hgap : 4096 * C ≤ U * (κ-κ')) (ha : SupportedFamily A)
    (hA : weight κ A ≤ 2*C) (hv : weight κ (high A) ≤ v) (hv' : v ≤ 1) :
    weight κ' (rotate U A - diag A) ≤ v/8 := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hv0 := (weight_nn _ _).trans hv
  obtain ⟨hr,hs⟩ := scale_step hu hC hκ hgap hv hv'
  apply (step_small ha h0 hκ hs).trans
  apply (mul_le_mul hr (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 6))
    (mul_nonneg (by norm_num) (weight_nn _ _)) (by positivity)).trans
  field_simp
  linarith

/-- Re-estimate the diagonal change at a fixed exponent below the whole
iteration. The gap of at least 1/4 avoids any dependence on the depth. -/
lemma rotation_drift (hu : 0 < U) (hC : 1 ≤ C) (hκ : 1/2 ≤ κ)
    (hbig : 16384*C ≤ U) (ha : SupportedFamily A)
    (hA : weight κ A ≤ 2*C) (hv : weight κ (high A) ≤ v) (hv' : v ≤ 1) :
    weight (1/4) (diag (rotate U A) - diag A) ≤ 1536 * C / U * v := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hv0 := (weight_nn _ _).trans hv
  have hk : 1/4 < κ := by linarith
  have hgap : 4096 * C ≤ U * (κ-1/4) := by
    linarith only [mul_le_mul_of_nonneg_left hκ hu.le,hbig]
  have hs := (scale_step hu hC hk hgap hv hv').2
  have hr : stepRate κ (1/4) U A ≤ 128*v/U := by
    apply (step_ratio hu hk _).trans
    rw [div_le_div_iff₀ (mul_pos hu (sub_pos.mpr hk)) hu]
    linarith only [mul_le_mul_of_nonneg_right hv hu.le,
      mul_le_mul_of_nonneg_right hκ (mul_nonneg hu.le hv0)]
  refine (diagonal_error _ _ _).trans ((step_small ha (by norm_num) hk hs).trans ?_)
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 6))
    (mul_nonneg (by norm_num) (weight_nn _ _)) (by positivity)).trans_eq ?_
  ring

end BeforeCut

end FixedU
