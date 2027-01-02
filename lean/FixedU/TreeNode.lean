-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology

open scoped InnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι]
abbrev Fiber (ι : Type) [Fintype ι] := EuclideanSpace ℂ ι

def mask (a : ι → ℝ) (x : Fiber ι) : Fiber ι :=
  WithLp.toLp 2 (fun i => (a i : ℂ) * x i)

def quadratic (A : Fiber ι →L[ℂ] Fiber ι) (x : Fiber ι) : ℝ := (⟪x, A x⟫_ℂ).re

lemma rotate_quad (A : Fiber ι →L[ℂ] Fiber ι) (u v : Fiber ι) (c s : ℝ)
    (h : c^2 + s^2 = 1) :
    quadratic A ((c : ℂ) • u + (s : ℂ) • v) + quadratic A ((c : ℂ) • v - (s : ℂ) • u) =
    quadratic A u + quadratic A v := by
  unfold quadratic
  rw [← Complex.add_re, ← Complex.add_re]
  congr 1
  have h' : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_sub_left, inner_add_right,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  linear_combination (⟪u,A u⟫_ℂ + ⟪v,A v⟫_ℂ) * h'

theorem shift_angle (A : Fiber ι →L[ℂ] Fiber ι) (x : Fiber ι) (β : ι → ℝ) (b : ℝ) :
    quadratic A (mask (fun i => Real.cos (β i)) x) +
    quadratic A (mask (fun i => Real.sin (β i)) x) =
    quadratic A (mask (fun i => Real.cos (β i - b)) x) +
    quadratic A (mask (fun i => Real.sin (β i - b)) x) := by
  let u := mask (fun i => Real.cos (β i)) x
  let v := mask (fun i => Real.sin (β i)) x
  have hc : mask (fun i => Real.cos (β i - b)) x =
      (Real.cos b : ℂ) • u + (Real.sin b : ℂ) • v := by
    ext i
    simp [u,v,mask,Real.cos_sub]
    ring
  have hs : mask (fun i => Real.sin (β i - b)) x =
      (Real.cos b : ℂ) • v - (Real.sin b : ℂ) • u := by
    ext i
    simp [u,v,mask,Real.sin_sub]
    ring
  rw [hc,hs,rotate_quad _ _ _ _ _ (Real.cos_sq_add_sin_sq b)]

lemma mask_le (x : Fiber ι) (a : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, |a i| ≤ r) :
    ‖mask a x‖ ≤ r * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [mask,WithLp.ofLp_toLp,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha i) _) (sq_nonneg _)

lemma cos_distance {a w : ℝ} (ha : |a| ≤ w) : |Real.cos a - 1| ≤ w^2 / 2 := by
  have hs : Real.sin (a/2)^2 ≤ (a/2)^2 := Real.sin_sq_le_sq
  have hc := Real.cos_two_mul (a/2)
  rw [mul_div_cancel₀ a (by norm_num : (2:ℝ) ≠ 0)] at hc
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
  nlinarith [Real.sin_sq_add_cos_sq (a/2), pow_le_pow_left₀ (abs_nonneg a) ha 2,
    sq_abs a]

lemma re_bilin_le (A : Fiber ι →L[ℂ] Fiber ι) (x y : Fiber ι) :
    (⟪x,A y⟫_ℂ).re ≤ ‖x‖ * (‖A‖ * ‖y‖) :=
  (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))

/-- One read inside a conserved block. The estimate uses the operator norm
without converting to a sum of absolute matrix entries. -/
theorem angle_node (A : Fiber ι →L[ℂ] Fiber ι) (x : Fiber ι) (β : ι → ℝ)
    (b ω : ℝ) (hω : 0 ≤ ω) (h : ∀ i, |β i - b| ≤ ω) :
    quadratic A (mask (fun i => Real.cos (β i)) x) +
    quadratic A (mask (fun i => Real.sin (β i)) x) ≤
    quadratic A x + 2 * ‖A‖ * ‖x‖ ^ 2 * ω ^ 2 := by
  rw [shift_angle A x β b]
  let u := mask (fun i => Real.cos (β i - b)) x
  let v := mask (fun i => Real.sin (β i - b)) x
  have hu : ‖u‖ ≤ ‖x‖ := by
    simpa only [one_mul] using mask_le x (fun i => Real.cos (β i-b)) zero_le_one
      (fun _ => Real.abs_cos_le_one _)
  have hv : ‖v‖ ≤ ω * ‖x‖ := mask_le x _ hω (fun i => Real.abs_sin_le_abs.trans (h i))
  have hd : ‖u - x‖ ≤ ω^2/2 * ‖x‖ := by
    have eq : u-x = mask (fun i => Real.cos (β i-b)-1) x := by
      ext i
      simp [u, mask, sub_mul]
    rw [eq]
    exact mask_le x _ (by positivity) (fun i => cos_distance (h i))
  have diff : quadratic A u - quadratic A x = (⟪u-x, A u⟫_ℂ).re + (⟪x,A (u-x)⟫_ℂ).re := by
    simp only [quadratic,inner_sub_left,map_sub,inner_sub_right,Complex.sub_re]
    ring
  have h1 := (re_bilin_le A (u-x) u).trans (mul_le_mul hd
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _)) (by positivity) (by positivity))
  have h2 := (re_bilin_le A x (u-x)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (norm_nonneg _))
  have h3 : quadratic A v ≤ (ω * ‖x‖) * (‖A‖ * (ω * ‖x‖)) :=
    (re_bilin_le A v v).trans (mul_le_mul hv
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) (by positivity) (by positivity))
  change quadratic A u + quadratic A v ≤ _
  linarith only [diff,h1,h2,h3]

end FixedU
