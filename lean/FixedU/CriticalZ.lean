-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PerturbedBounds
public import FixedU.Comparison
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface
variable {d : Dim} {ν J ζ C₀ ε x m : ℝ} {Z : Perturbation d} {e : ℝ → ℝ}

lemma energy_near_linear (d : Dim) {c : ℝ} (hc : 0 < c) (hc' : c ≤ rhoStarConst d)
    (hζ : 0 < ζ) :
    ∀ᶠ J : ℝ in 𝓝[>] 0, |energy d J (c * J ^ densExp d) - kappaConst d * c * J| ≤
      ζ * c * J := by
  filter_upwards [self_mem_nhdsWithin, density_small d hc, volume_bounds d hζ] with J hj hd hv
  change 0 < J at hj
  have h := hv (thermodynamic d hj).1
  have hlo := h.1 _ hd
  have hhi := h.2 _ ⟨hd.1, mul_le_mul_of_nonneg_right hc' (by positivity)⟩
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlo
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)] at hhi
  have hm (x : ℝ) : x * (c * J ^ densExp d) * J ^ costExp d = x * c * J := by
    rw [← mul_assoc, mul_assoc (x * c), mul_comm (J ^ densExp d), scale_product d hj]
  rw [hm] at hlo hhi
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi,show 0 < ζ*c*J by positivity]

lemma scaled_change (d : Dim) {c : ℝ} (hc : 0 < c) (hc' : c ≤ rhoStarConst d)
    (hζ : 0 < ζ) (hC : 0 ≤ C₀) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ J : ℝ in 𝓝[>] 0,
      ∀ Z : Perturbation d, Z.Admissible J C₀ ε₀ → ∀ e : ℝ → ℝ, HasLimit d (Z.excess J) e →
        |e (c * J ^ densExp d) / J - kappaConst d * c| ≤ ζ * c := by
  have hzero : Tendsto (fun J : ℝ => J) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (hzero.rpow_const (Or.inr (dens_pos d).le)).const_mul (shortFactor d C₀)
  rw [Real.zero_rpow (dens_pos d).ne',mul_zero] at hlim
  refine ⟨ζ*c/8,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,density_small d hc,
    energy_near_linear d hc hc' (half_pos hζ),
    hlim.eventually (gt_mem_nhds (show 0 < ζ/4 by positivity))] with J hj hd ha hb
  change 0 < J at hj
  intro Z hZ e he
  have ht := infinite_change hZ hj hC he hd
  have hsub (x y : ℝ) : x/J - y = (x-y*J)/J := by
    rw [sub_div,mul_div_cancel_right₀ _ hj.ne']
  rw [hsub,abs_div,abs_of_pos hj,div_le_iff₀ hj]
  apply (abs_sub_le _ (energy d J (c * J ^ densExp d)) _).trans
  apply (add_le_add ht ha).trans
  linarith only [mul_le_mul_of_nonneg_right hb.le (mul_pos hc hj).le]

/-- Chord comparison in scaled variables. Only the two endpoint energies
and a supporting line are needed. -/
lemma scaled_chords {x y z K v e₀ e₁ : ℝ}
    (hv : 0 < v) (hv' : v < 1) (hy : 0 < y) (hy' : y ≤ 1)
    (hx : x = (1-v)*y) (hz : 0 < z)
    (hlo : (K-z)*x ≤ e₀) (hhi : e₁ ≤ (K+z)*y)
    (hp : 0 ≤ m*x-e₀) (hs : e₀ + m*(y-x) ≤ e₁) :
    |m-K| ≤ 3*z/v ∧ m*x-e₀ ≤ 3*z/v := by
  have h0 : 0 < x := hx.symm ▸ mul_pos (sub_pos.mpr hv') hy
  have hu : m-K ≤ 2*z/v := by
    rw [le_div_iff₀ hv]
    apply le_of_mul_le_mul_right _ hy
    rw [hx] at hlo hs
    linarith only [hs,hlo,hhi,mul_pos (mul_pos hz hv) hy]
  have hl : K-z ≤ m := le_of_mul_le_mul_right (hlo.trans (sub_nonneg.mp hp)) h0
  have hu' : z ≤ z/v := by
    rw [le_div_iff₀ hv]
    exact mul_le_of_le_one_right hz.le hv'.le
  have hx' : x ≤ 1 := by
    rw [hx]
    exact (mul_le_of_le_one_left hy.le (by linarith)).trans hy'
  have hsmall := mul_le_mul_of_nonneg_right hu h0.le
  have h1 := mul_le_of_le_one_right (show 0 ≤ 2*z/v by positivity) hx'
  have h2 := mul_le_of_le_one_right hz.le hx'
  rw [abs_le,mul_div_assoc]
  rw [mul_div_assoc] at hu hsmall h1
  refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith only [hl,hu,hu',hlo,hsmall,h1,h2,hz]

end FixedU
