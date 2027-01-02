-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PointwiseTrial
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

open MeasureTheory Join Leaf Restore
variable {d : Dim} {L : ℕ} [NeZero L] {U a₀ μ p C₀ ε B : ℝ} {Z : Interaction d}
    {I J : SetOfSites d L} {f f' : Ensemble d L}
    {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}

/-- Integrate the variational inequality, allowing any integrable
majorant for the layer. No independent measurability assumption for
the choice of layer spins is required. -/
theorem observed_trial (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (hg : Gap (d := d) I J) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    {F : Ω → ι → Vec d L} (h₁ : Observes ν I f F) (h₂ : Observes ν J f' F)
    (hd : ∀ z i, ∀ x ∉ I ∪ J, doubleOp x (F z i) = 0)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (hcap : ∀ᵐ z ∂ν, tested (d := d) (layerTest (d := d) U (exchangeDensity d.toNat)
      (reducedSlope d U μ C₀) (I ∪ J)ᶜ) (F z) ≤ b z) :
    margin (d := d) U p C₀ ε κ I J ≤ f.energy Z U a₀ μ I κ + f'.energy Z U a₀ μ J 0 +
      ∫ z, b z ∂ν := by
  let C := margin (d := d) U p C₀ ε κ I J
  obtain ⟨hi,he⟩ := h₁ 1 .one
  obtain ⟨hi₁,he₁⟩ := h₁ _ (grand_local Z U a₀ μ I κ)
  obtain ⟨hi₂,he₂⟩ := h₂ _ (grand_local Z U a₀ μ J 0)
  have hh := integral_mono_ae (hi.const_mul C) ((hi₁.add hi₂).add hb)
    (hcap.mono fun z hz => (family_trial h hl ha hg κ hk (F z) (hd z)).trans
      (add_le_add_right hz _))
  simp only [Pi.add_apply] at hh
  have hi₃ : Integrable (fun z =>
      tested (d := d) (grandTest Z U a₀ μ I κ) (F z) +
      tested (d := d) (grandTest Z U a₀ μ J 0) (F z)) ν := hi₁.add hi₂
  rw [integral_const_mul,he,avg_identity,mul_one,integral_add hi₃ hb,
    integral_add hi₁ hi₂,he₁,he₂,grand_avg,grand_avg] at hh
  exact hh

end ExactHubbard.Coherent
