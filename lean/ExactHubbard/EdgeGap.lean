-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Maximal
public import ExactHubbard.Stability
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim}

/-- The scaled energy at the midpoint is within twice the requested
tolerance times the density of its linear leading term. -/
lemma mid_lower (d : Dim) {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) :
    ∀ᶠ J : ℝ in 𝓝[>] 0, (kappaConst d - 2*ε) * t * J ≤
      hubEnergy d (4/J) (t * J ^ densExp d) := by
  filter_upwards [self_mem_nhdsWithin, density_small d ht, volume_bounds d he,
    scaled_comparison d he ht] with J hj hs hv hcmp
  change 0 < J at hj
  have h := (hv (thermodynamic d hj).1).1 _ hs
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
  have hz : t * J ^ densExp d * J ^ costExp d = t*J := by
    rw [mul_assoc, mul_comm (J ^ densExp d), scale_product d hj]
  rw [mul_assoc (kappaConst d - ε), hz] at h
  linarith only [h,(abs_le.mp hcmp).1]

/-- A three-point chord test. An unknown intercept cancels completely. -/
lemma three_points {t r c g ε κ J z : ℝ} (ht : t < r) (hr : r < c)
    (hj : 0 < J) (he : ε * ((c-t)*r + 2*(c-r)*t + (r-t)*c) < (r-t)*g)
    (e : ℝ → ℝ) (h₁ : (κ-2*ε)*t*J ≤ e (t*z))
    (h₂ : e (r*z) ≤ κ*r*J + ε*r*J) (h₃ : (κ*c+g)*J-ε*c*J ≤ e (c*z))
    (hz : 0 < z) : ¬ Straight e (t*z) (c*z) := by
  rintro ⟨m,p,hs⟩
  have htr := mul_le_mul_of_nonneg_right ht.le hz.le
  have hrc := mul_le_mul_of_nonneg_right hr.le hz.le
  rw [hs _ ⟨le_rfl,htr.trans hrc⟩] at h₁
  rw [hs _ ⟨htr,hrc⟩] at h₂
  rw [hs _ ⟨htr.trans hrc,le_rfl⟩] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr.le),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (ht.trans hr).le),
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr ht.le),
    mul_lt_mul_of_pos_right he hj]

theorem no_extension (d : Dim) {c : ℝ} (hc : rhoStarConst d < c) :
    ∀ᶠ U : ℝ in atTop, ¬ Straight (hubEnergy d U) (critical d U / 2)
      (c * polaronR d U ^ (-d.toReal)) := by
  let r := rhoStarConst d
  let t := r/2
  have hr : 0 < r := Sec1.rhoStarConst_pos d
  have ht : 0 < t := half_pos hr
  have htr : t < r := half_lt_self hr
  have htc : t < c := htr.trans hc
  have hcr : 0 < c := hr.trans hc
  obtain ⟨g,hg,hgap⟩ := projected_gap d hc
  let B := (c-t)*r + 2*(c-r)*t + (r-t)*c
  have hp : 0 < B := by
    have h₁ := sub_pos.mpr htr
    have h₂ := sub_pos.mpr (show r < c from hc)
    have h₃ := sub_pos.mpr htc
    unfold B
    positivity
  let ε := (r-t)*g/2/B
  have hu : 0 < (r-t)*g := mul_pos (sub_pos.mpr htr) hg
  have he : 0 < ε := div_pos (half_pos hu) hp
  have hsmall : ε * B < (r-t)*g := by
    unfold ε
    rw [div_mul_cancel₀ _ hp.ne']
    exact half_lt_self hu
  have h : ∀ᶠ J : ℝ in 𝓝[>] 0,
      ¬ Straight (hubEnergy d (4/J)) (t * J^densExp d) (c * J^densExp d) := by
    filter_upwards [self_mem_nhdsWithin, hgap, mid_lower d ht he,
      scaled_comparison d he hr, scaled_comparison d he hcr] with J hj hgap h1 h2 h3
    change 0 < J at hj
    apply three_points htr hc hj hsmall _ h1 _ _ (by positivity)
    · have hr' : energy d J (r * J^densExp d) ≤ kappaConst d * r * J := hgap.2
      linarith only [hr', (abs_le.mp h2).2]
    · linarith only [hgap.1, (abs_le.mp h3).1]
  filter_upwards [small_exchange.eventually h, eventually_gt_atTop (0:ℝ)] with U hU hu'
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu'
  have hx := length_vol d hj
  have hU' : 4 / exchangeJ U = U := exchange_of_inverse U
  rw [hU'] at hx hU
  rw [critical,hx,← div_mul_eq_mul_div]
  exact hU

end ExactHubbard
