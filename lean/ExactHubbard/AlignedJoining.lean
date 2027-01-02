-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnJoin
public import ExactHubbard.ThinCubic
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard

open SquareTJ

/-- Proposition 7.1 with the aligned tori prescribed in [9, Proposition 7.1]
and [10, Proposition 6.1]. The period divides L and the block side divides L.
The measurement selection on the first side in dimension three need only
cover the cells meeting surface cubes. The first ensemble is arbitrary. The reference must meet the specified grand-energy bound. -/
def AlignedDenseLaw : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/16),
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, Coherent.Thin.Aligned3D b C₀ ∧
    ∀ α c₀ : ℝ, alphaMin2D ≤ α → α < 1/(Real.pi-1) → 0 < c₀ → c₀ ≤ 1/100 →
      Coherent.Aligned2D b C₀ α c₀

theorem aligned_7_1_proved : AlignedDenseLaw := by
  intro C₀ hc
  refine ⟨1/16,⟨by norm_num,le_rfl⟩,?_⟩
  intro b hb
  exact ⟨Coherent.Thin.torus_cubic hc hb,fun _ _ => Coherent.planar_sharp hc hb⟩

end ExactHubbard
