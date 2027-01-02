-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ObservedTrial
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
    {α β γ δ ζ ι κ Ω Ψ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype ζ] [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {ν : Measure Ω} {ρ : Measure Ψ} [SFinite ν] [SFinite ρ]
    {g g' : Occupation d L → ℝ}
    {u : Ω → ι → Occupation d L → Fock α} {v : Ψ → κ → Occupation d L → Fock β}
    {W : Ω × Ψ → Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Ω × Ψ → Fock γ}

/-- Each exterior label may have its own isometry and spin texture.
The bound on the interposed layer is the only energy input beyond
the physical constraints and the minimum on the entire torus. -/
theorem joint_trial (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (hg : Gap (d := d) I J) (k : V d L → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) (U/4))
    (hu : Represents ν I f u) (hv : Represents ρ J f' v)
    (h₁ : Order I g) (h₂ : Order (I ∪ J) g')
    (hW : ∀ z, (W z)ᴴ * W z = 1) (hw : ∀ z, ‖w z‖ = 1)
    (D : Ω × Ψ → LayerMap (I ∪ J) δ ζ)
    {b : Ω × Ψ → ℝ} (hb : Integrable b (ν.prod ρ))
    (hcap : ∀ᵐ z ∂ν.prod ρ, tested (d := d) (layerTest (d := d) U (exchangeDensity d.toNat)
      (reducedSlope d U μ C₀) (I ∪ J)ᶜ)
      (assemble I J g g' (W z) (w z) (D z) (u z.1) (v z.2)) ≤ b z) :
    margin (d := d) U p C₀ ε k I J ≤ f.energy Z U a₀ μ I k + f'.energy Z U a₀ μ J 0 +
      ∫ z, b z ∂ν.prod ρ := by
  obtain ⟨hF,hF',_⟩ := measured_marginals hu hv h₁ h₂ hg.disjoint hW hw D
  refine observed_trial h hl ha hg k hk hF hF' ?_ hb hcap
  intro z i x hx
  exact (D z).double_zero _ _ _ _ hx

end ExactHubbard.Coherent
