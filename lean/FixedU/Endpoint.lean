-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Gap
public import FixedU.Envelope
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

theorem comparison (d : Dim) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J : ℝ in 𝓝[>] 0, ∀ δ ∈ Set.Icc (0:ℝ) 1,
      |hubEnergy d (4/J) δ - energy d J δ| ≤ ε * J ^ costExp d * δ := by
  filter_upwards [self_mem_nhdsWithin, comparison_finite d he] with J hj h
  intro δ hδ
  exact envelope_bound _ _ _ _ _ ((density_rounded d hδ.1).const_mul (ε * J ^ costExp d))
    (limit_rounded (thermodynamic d hj).1 hδ)
    (Eventually.of_forall fun n => h _ (side_size n) _ (rounded_le d hδ n))

theorem scaled_comparison (d : Dim) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∀ᶠ J : ℝ in 𝓝[>] 0,
      |hubEnergy d (4/J) (c * J ^ densExp d) - energy d J (c * J ^ densExp d)| ≤ ε * c * J := by
  filter_upwards [self_mem_nhdsWithin, comparison d he, density_small d hc] with J hj h hd
  apply (h _ hd).trans
  exact le_of_eq (by rw [mul_mul_mul_comm, scale_product d hj])

/-- The obstruction already holds for the upper envelope. Its two
possible witnessing densities are the critical density and the proposed
endpoint. This proof uses no assumption about the perturbed model. -/
theorem endpoint (d : Dim) : EndpointLaw d := by
  intro c hc
  have hr := Sec1.rhoStarConst_pos d
  obtain ⟨g, hg, hgap⟩ := projected_gap d hc
  obtain ⟨ε, b, he, hb, htest⟩ := slope_obstruction hr hc hg
  refine ⟨b, hb, ?_⟩
  have hs : ∀ᶠ J : ℝ in 𝓝[>] 0, ∀ m : ℝ,
      ∃ δ ∈ Set.Icc (0:ℝ) (c * polaronR d (4 / J) ^ (-d.toReal)),
        b * J ≤ |hubEnergy d (4/J) δ - m * δ| := by
    filter_upwards [self_mem_nhdsWithin, hgap, scaled_comparison d he hr,
      scaled_comparison d he (hr.trans hc)] with J hj hgap hsmall hlarge
    change 0 < J at hj
    rw [length_vol d hj]
    intro m
    have h := htest J (J ^ densExp d) (kappaConst d) m
      (hubEnergy d (4/J) (rhoStarConst d * J ^ densExp d))
      (hubEnergy d (4/J) (c * J ^ densExp d)) hj
      (by linarith only [hgap.2, (abs_le.mp hsmall).2])
      (by linarith only [hgap.1, (abs_le.mp hlarge).1])
    rcases h with h|h
    · exact ⟨_, ⟨by positivity, mul_le_mul_of_nonneg_right hc.le (by positivity)⟩, h⟩
    · exact ⟨_, ⟨mul_nonneg (hr.trans hc).le (by positivity), le_rfl⟩, h⟩
  filter_upwards [small_exchange.eventually hs] with U hu
  have eq : 4 / exchangeJ U = U := exchange_of_inverse U
  rwa [eq] at hu

theorem corollary_for_limit (d : Dim) {e : ℝ → ℝ → ℝ}
    (h : ∀ᶠ U in atTop, HasLimit d (hubExcess d U) (e U)) (c : ℝ) (hc : rhoStarConst d < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ U : ℝ in atTop,
      ∀ m : ℝ, ∃ δ ∈ Set.Icc (0 : ℝ) (c * polaronR d U ^ (-d.toReal)),
        b * exchangeJ U ≤ |e U δ - m * δ| := by
  obtain ⟨b, hb, hres⟩ := endpoint d c hc
  refine ⟨b,hb,?_⟩
  filter_upwards [hres, h, eventually_gt_atTop (0:ℝ),
    small_exchange.eventually (density_small d ((Sec1.rhoStarConst_pos d).trans hc))] with U hu hf hp hd
  intro m
  obtain ⟨δ,hδ,hm⟩ := hu m
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hp
  have heq := length_vol d hj
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at heq
  have hδ' : δ ∈ Set.Icc (0:ℝ) 1 := ⟨hδ.1,hδ.2.trans (by rw [heq]; exact hd.2)⟩
  exact ⟨δ,hδ,by rwa [← limit_identification hf δ hδ']⟩

end FixedU
