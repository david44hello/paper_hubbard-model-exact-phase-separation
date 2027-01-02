-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerEdges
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

open Join Leaf Restore
variable {d : Dim} {L : ℕ} [NeZero L] {U a₀ μ p C₀ ε B : ℝ} {Z : Interaction d}
    {f f' Ξ : Ensemble d L} {I J : SetOfSites d L}

def reducedSlope (d : Dim) (U μ C₀ : ℝ) := μ - shortFactor d C₀ / polaronR d U^d.toNat

theorem shifted_trial (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (hg : Gap (d := d) I J) (hf : Same I Ξ f) (hf' : Same J Ξ f')
    (hc : ∀ x ∉ I ∪ J, Ξ.avg (doubleOp x) = 0)
    (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) :
    let A := (I ∪ J)ᶜ;
    -p * volume d U L - cost (d := d) U ε κ I ≤
      f.energy Z U a₀ μ I κ + f'.energy Z U a₀ μ J 0 +
      layerEnergy Ξ U (exchangeDensity d.toNat) (reducedSlope d U μ C₀) A +
      shortFactor d C₀ / polaronR d U^d.toNat * edgeSize (d := d) I J +
      2 * ε * regionVol (d := d) U A := by
  intro A
  have hr := polaronR_pos d h.pos
  have hC := h.positive
  have hv : 0 ≤ regionVol (d := d) U A := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hK : 0 ≤ shortFactor d C₀ / polaronR d U^d.toNat := by unfold shortFactor; positivity
  have h₁ := trial h hl hg hf hf' hc κ hk
  have h₂ := mul_le_mul_of_nonneg_left (layer_count Ξ hc) hK
  have h₃ := mul_le_mul_of_nonneg_right (abs_le.mp ha).2 hv
  dsimp only [layerEnergy,reducedSlope,A] at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Coherent
