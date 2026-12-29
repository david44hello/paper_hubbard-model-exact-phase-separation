-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ZeroDensity
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf
variable {L n : ℕ} [NeZero L] {I A N : SetOfSites d L}
    {U C₀ ε μ a₀ : ℝ} {Z : Interaction d}
    {r : Recorded d L n} {f : Ensemble d L}

/-- First step near the contour. All interactions outside the two
interiors have at least one site in Y. The vector on Y need not be
projected and the site potential may depend on the whole record. -/
theorem to_projected (hu : 24 ≤ U) (hb : Budget d U C₀) (hc : 0 ≤ C₀)
    (hm : 0 ≤ μ) (hl : 3 ≤ L) (hZ : Z.Bounds U C₀ ε) (hbulk : Z.Bulk U a₀)
    (hA : Z.BoundsAt U C₀ ε L) (hgap : Gap (d := d) I A)
    (h : f.RecordedBy r) (hs : expandTwo (d := d) (I ∪ A)ᶜ ⊆ N)
    (κ : V d L → ℝ) (hk : ∀ x, κ x ≤ U/4) :
    let Y := (I ∪ A)ᶜ
    f.energy Z U a₀ μ I κ + f.energy Z U a₀ μ A κ +
      projectedEnergy r U (exchangeDensity d.toNat) μ Y ≤
    f.energy Z U a₀ μ Finset.univ κ + 2 * ε * regionVol (d := d) U Y +
      272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (localDoublons N) +
      shortFactor d C₀ / polaronR d U^d.toNat * (∑ x ∈ N, count f x) := by
  intro Y
  have h₁ := projected_comparison hu hc hm hl hA h hs (exchangeDensity d.toNat) a₀ κ hk
  have h₂ := (abs_le.mp (background hb hc hZ hbulk)).1
  have hv : 0 ≤ regionVol (d := d) U (I ∪ A)ᶜ :=
    div_nonneg (Nat.cast_nonneg _) (pow_pos (polaronR_pos d (by linarith : 0 < U)) _).le
  rw [hgap.three_regions hA]
  unfold Y
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hv]

end ExactHubbard.Restore
