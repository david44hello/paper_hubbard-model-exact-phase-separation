-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Transfer
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

/-- A scaled test at a single subcritical density. -/
lemma subcritical_test (d : Dim) {c ε : ℝ} (hc : 0 < c) (hc' : c ≤ rhoStarConst d)
    (he : 0 < ε) :
    ∀ᶠ J : ℝ in 𝓝[>] 0,
    |hubEnergy d (4/J) (c * J ^ densExp d) - kappaConst d * c * J| ≤ 2 * ε * c * J := by
  filter_upwards [self_mem_nhdsWithin, density_small d hc, volume_bounds d he,
    scaled_comparison d he hc] with J hj hd hvol hgap
  change 0 < J at hj
  have hv := hvol (thermodynamic d hj).1
  have hlo := hv.1 _ hd
  have hhi := hv.2 _ ⟨hd.1, mul_le_mul_of_nonneg_right hc' (by positivity)⟩
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlo
  rw [inv_mul_eq_div, div_le_iff₀ (by positivity)] at hhi
  have hm (x : ℝ) : x * (c * J ^ densExp d) * J ^ costExp d = x * c * J := by
    rw [← mul_assoc, mul_assoc (x * c), mul_comm (J ^ densExp d), scale_product d hj]
  rw [hm] at hlo hhi
  rw [abs_le] at hgap ⊢
  constructor <;> linarith only [hgap.1, hgap.2, hlo, hhi, show 0 < ε * c * J by positivity]

lemma rare_error {t : ℝ} (ht : 0 < t) :
    ∀ᶠ U : ℝ in atTop, tolerance U ≤ t * exchangeJ U := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (error_decay 1).eventually (gt_mem_nhds (show (0:ℝ) < t*4 by positivity))] with U hu h
  rw [Real.rpow_one] at h
  rw [exchangeJ, ← mul_div_assoc, le_div_iff₀ hu, mul_comm]
  exact h.le

theorem limit_of_slopes (d : Dim) {ν : ℝ} (hn : 0 < ν) (hn' : ν < 1)
    {m : ℝ → ℝ} (hm : ∀ᶠ U : ℝ in atTop, GoodSlope d ν U (m U)) :
    Tendsto (fun U => m U * polaronR d U ^ 2) atTop (𝓝 (kappaConst d)) := by
  let c := (1 - ν) * rhoStarConst d
  have hc : 0 < c := mul_pos (sub_pos.mpr hn') (Sec1.rhoStarConst_pos d)
  have hc' : c ≤ rhoStarConst d :=
    mul_le_of_le_one_left (Sec1.rhoStarConst_pos d).le (by linarith)
  rw [Metric.tendsto_nhds]
  intro ε he
  have hq : 0 < ε / 4 := by positivity
  filter_upwards [hm, eventually_gt_atTop (0:ℝ), rare_error (mul_pos hq hc),
    small_exchange.eventually (subcritical_test d hc hc' hq)] with U hu hp ht h
  let J := exchangeJ U
  have hj : 0 < J := div_pos (by norm_num) hp
  have hU : 4 / J = U := exchange_of_inverse U
  change |hubEnergy d (4 / J) (c * J ^ densExp d) - kappaConst d * c * J| ≤
    2 * (ε / 4) * c * J at h
  rw [hU] at h
  have herr := (hu (c * J ^ densExp d) ⟨by positivity, le_rfl⟩).trans ht
  have hpow : polaronR d U ^ 2 * J = J ^ densExp d := by
    have hsq := length_sq d hj
    rw [hU] at hsq
    rw [hsq, inv_mul_eq_div, div_eq_iff (by positivity), mul_comm]
    exact (scale_product d hj).symm
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ c * J by positivity)
  rw [← abs_of_pos (show 0 < c * J by positivity), ← abs_mul,
    abs_of_pos (show 0 < c * J by positivity), abs_lt]
  rw [abs_le] at h herr
  have eq : (m U * polaronR d U ^ 2 - kappaConst d) * (c * J) =
      m U * (c * J ^ densExp d) - kappaConst d * c * J := by
    rw [← hpow]; ring
  rw [eq]
  change - (ε / 4 * c * J) ≤ _ ∧ _ ≤ ε / 4 * c * J at herr
  constructor <;> linarith only [h.1,h.2,herr.1,herr.2,show 0 < ε * c * J by positivity]

/-- Theorem 1.1 from convergence, the sector reduction, and exact affinity.
The selected slope is common to all densities in the printed interval. -/
theorem energy_of_reduction (d : Dim) (hl : LimitLaw d)
    (hr : ReductionLaw d) (hs : StableLaw d) : EnergyLaw d := by
  intro ν hn hn'
  have ht := slopes_exist d hr hs hn hn'
  classical
  let m (U : ℝ) := if h : ∃ μ, GoodSlope d ν U μ then h.choose else 0
  have hm : ∀ᶠ U : ℝ in atTop, GoodSlope d ν U (m U) := by
    filter_upwards [ht] with U hu
    simp only [m, dite_eq_left hu]
    exact hu.choose_spec
  exact ⟨m, limit_of_slopes d hn hn' hm, hl.and hm⟩

end FixedU
