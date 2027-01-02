-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnEndpoint
public import ExactHubbard.PlanarAligned
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent

open HubbardCoexistence HubbardSurface SquareTJ SquareTJ.Statements2D

/-- The measured planar energy keeps a strictly positive part of the
jump term at every coefficient in the analytic interval. -/
theorem positive_gain {α : ℝ} (h : alphaMin2D ≤ α) (h' : α < 1/(Real.pi-1)) :
    PositiveGain α := by
  letI : Turning := ⟨α,h,by rwa [HubbardPlane.alphaSharp_eq]⟩
  exact PlanarCost.square_gainAt

theorem rational_lt_analytic : alphaMax2D < 1/(Real.pi-1) := by
  rw [lt_div_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi - 1)]
  unfold alphaMax2D HubbardPlane.alpha2
  linarith only [Real.pi_lt_d4]

/-- The planar dense comparison with the dyadic divisibility on the
ambient torus and the entire rational interval of coefficients. -/
theorem planar_range {C₀ b α c₀ : ℝ} (hc : 0 < C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hα : alphaMin2D ≤ α) (hu : α < alphaMax2D) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1/100) :
    Aligned2D b C₀ α c₀ :=
  planar_of_gain hc hb (hu.trans rational_lt_analytic) hc₀ hc₁ (positive_gain hα (hu.trans rational_lt_analytic))

/-- The full planar range with the torus convention of the joining lemma. -/
theorem planar_sharp {C₀ b α c₀ : ℝ} (hc : 0 < C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hα : alphaMin2D ≤ α) (hu : α < 1/(Real.pi-1)) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1/100) :
    Aligned2D b C₀ α c₀ :=
  planar_of_gain hc hb hu hc₀ hc₁ (positive_gain hα hu)

end ExactHubbard.Coherent
