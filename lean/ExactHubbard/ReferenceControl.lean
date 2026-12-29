-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TorusPrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open FixedU.Marginal Join Restore
variable {d : Dim} {L n : ℕ} [NeZero L] {U C₀ a₀ p m ε B ξ : ℝ} {Z : Interaction d}
    {r : Recorded d L n} {f : Ensemble d L} {g : TJConf (V d L) → ℝ}

theorem tolerances (d : Dim) (C₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ U : ℝ in atTop, refLoss d U C₀ ≤ δ ∧
      |shortFactor d C₀ / polaronR d U^d.toNat| ≤ δ := by
  have hr := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp (Layout.radii d)
  have h₁ : Tendsto (fun U : ℝ => refLoss d U C₀) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have h₂ : Tendsto (fun U : ℝ => shortFactor d C₀ / polaronR d U^d.toNat) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  filter_upwards [h₁.eventually (ge_mem_nhds hδ),h₂.abs.eventually (ge_mem_nhds
    (by simpa only [abs_zero] using hδ : |(0:ℝ)| < δ))] with U h₁ h₂
  exact ⟨h₁,h₂⟩

theorem physical_load (d : Dim) (C₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∀ {L n : ℕ} [NeZero L] {a₀ p m ε ξ : ℝ} {Z : Interaction d},
      AllowedAt Z L U C₀ (kappaConst d+1) ε m → IsEvenTorusSize L → polaronR d U ≤ L →
      |a₀ - exchangeDensity d.toNat| ≤ ε → Lowest Z U a₀ m L p → -1 ≤ p → ξ ≤ 1 →
    ∀ {r : Recorded d L n} {f : Ensemble d L} {g : TJConf (V d L) → ℝ},
      f.RecordedBy r → IsLocalGauge (torusGraph d.toNat L) g →
      f.energy Z U a₀ m Finset.univ 0 ≤ (-p+ξ)*volume d U L →
      Reference.load (polaronR d U) Finset.univ g (numbered r) ≤
        C * vol d (polaronR d U) (Finset.univ : Region d L) := by
  have hk := Sec1.kappaConst_pos d
  obtain ⟨C,R₀,hC,_,h⟩ := load_bound d (show 0 < kappaConst d + 2 by positivity)
  refine ⟨10+C,by positivity,?_⟩
  filter_upwards [tolerances d C₀ one_pos,(Layout.radii d).eventually_ge_atTop R₀]
    with U he hR
  intro L n inst a₀ p m ε ξ Z hA ht hL ha hl hp hξ r f g hr hg hf
  have hm : raisedSlope d U m C₀ ≤ kappaConst d + 2 := by
    unfold raisedSlope
    linarith only [hA.slope.2,(abs_le.mp he.2).2]
  have h₁ := h hR hm ht hL hg (numbered r)
  have h₂ := ref_cost hA ht ha hr hg hl hξ hf
  have h₃ : -p+ξ+2*ε+refLoss d U C₀ ≤ 5 := by linarith only [hp,hξ,hA.small.2,he.1]
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hA.pos) _)
  dsimp only at h₁
  rw [GlueAverage.vol_univ] at h₁ ⊢
  unfold volume at *
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ hv.le]

end ExactHubbard.Coherent
