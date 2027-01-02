-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
public import WeakExchange.Thermo
public import WeakExchange.Separation
public import HubbardCoexistence.Phys.TheoremThree
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface HubbardCoexistence.Phys

theorem small_exchange : Tendsto exchangeJ atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · exact tendsto_const_nhds.div_atTop tendsto_id
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with U hU
    exact div_pos (by norm_num) hU

theorem density_small (d : Dim) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ J : ℝ in 𝓝[>] 0, c * J ^ densExp d ∈ Set.Icc (0:ℝ) 1 := by
  have hzero : Tendsto (fun J : ℝ => J) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (hzero.rpow_const (Or.inr (dens_pos d).le)).const_mul c
  rw [Real.zero_rpow (dens_pos d).ne', mul_zero] at hlim
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds zero_lt_one)] with J hj h
  change 0 < J at hj
  exact ⟨by positivity, h.le⟩

/-- A strict positive gap, proportional to J, above the linear comparison
at any fixed rescaled density strictly larger than the critical density. -/
theorem projected_gap (d : Dim) {c : ℝ} (hc : rhoStarConst d < c) :
    ∃ g : ℝ, 0 < g ∧ ∀ᶠ J : ℝ in 𝓝[>] 0,
      (kappaConst d * c + g) * J ≤ energy d J (c * J ^ densExp d) ∧
      energy d J (rhoStarConst d * J ^ densExp d) ≤ kappaConst d * rhoStarConst d * J := by
  obtain ⟨t, ζ, ht, hζ, hgap⟩ := choose_comparison d hc
  have ht0 := zero_lt_one.trans ht
  have hscale : Tendsto (fun J : ℝ => t * J) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hzero : Tendsto (fun J : ℝ => J) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hzero.const_mul t
    · exact eventually_mem_nhdsWithin.mono fun _ hj => mul_pos ht0 hj
  refine ⟨_, sub_pos.mpr hgap, ?_⟩
  filter_upwards [self_mem_nhdsWithin, density_small d ((Sec1.rhoStarConst_pos d).trans hc),
    volume_bounds d hζ, hscale.eventually (volume_bounds d hζ)] with J hj hx h1 h2
  change 0 < J at hj
  have hJ := (thermodynamic d hj).1
  have hT := (thermodynamic d (mul_pos ht0 hj)).1
  have hcmp := compare_exchange hj (le_mul_of_one_le_left hj.le ht.le) hJ hT hx
  have hlo := (h2 hT).1 _ hx
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity), Real.mul_rpow ht0.le hj.le] at hlo
  have hu := (h1 hJ).2 _ ⟨mul_nonneg (Sec1.rhoStarConst_pos d).le (by positivity), le_rfl⟩
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)] at hu
  have hmul (x : ℝ) : x * J ^ densExp d * J ^ costExp d = x * J := by
    rw [mul_assoc, mul_comm (J ^ densExp d), scale_product d hj]
  constructor
  · linarith only [hlo, hcmp, hmul ((kappaConst d - ζ) * c * t ^ costExp d)]
  · linarith only [hu, hmul (kappaConst d * rhoStarConst d)]

theorem size_large (d : Dim) :
    Tendsto (fun J : ℝ => polaronR d (4 / J)) (𝓝[>] 0) atTop := by
  have hd := Sec1.dim_toReal_pos d
  simp only [polaronR, exchange_of_inverse]
  exact tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num) (by positivity))

lemma hubExcess_eq (d : Dim) (U : ℝ) (L h : ℕ) [NeZero L] :
    hubExcess d U L h = torusX d L U h / (torusSites d L : ℝ) := by
  simp only [hubExcess, dite_eq_right (NeZero.ne L)]

theorem comparison_finite (d : Dim) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℝ in 𝓝[>] 0, ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L →
    ∀ h ≤ torusSites d L, |hubExcess d (4/J) L h - finiteEnergy d J L h| ≤
      ε * J ^ costExp d * holeDensity d L h := by
  obtain ⟨R, _, h⟩ := compare_small d ε he
  filter_upwards [self_mem_nhdsWithin, (size_large d).eventually_ge_atTop R] with J hj hl
  change 0 < J at hj
  intro L inst hL n hn
  rw [hubExcess_eq, finiteEnergy_eq, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (torusSites d L) : (0:ℝ) ≤ _),
    holeDensity, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hz : n = 0
  · simp [hz, torusX, torusY, HubbardCoexistence.excessX, HubbardCoexistence.excessY]
  have hc := h L (4/J) n hL (by positivity) hl (by omega) hn
  rw [length_sq d hj, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (J ^ costExp d)⁻¹),
    inv_mul_eq_div, div_le_iff₀ (by positivity)] at hc
  linarith only [hc]

end FixedU
