-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NumberSlices
public import ExactHubbard.EraseAll
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

/-- The two supporting slopes converge to the same model constant.
The pressure at the upper contact tends to zero. -/
theorem slopes {C₀ b ζ : ℝ} (hC : 0 ≤ C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hz : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
      ∀ Z : Interaction d, Z.Bounds U C₀ ε → ∀ H : Contacts Z U b,
      |H.m-kappaConst d| ≤ ζ ∧ |H.m'-kappaConst d| ≤ ζ ∧ 0 ≤ H.p ∧ H.p ≤ ζ := by
  obtain ⟨ε,hε,h⟩ := contact_control (d := d) hC hb hz
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with U ht hu
  intro ε' he Z hZ
  exact ht ε' he Z (cost_control _ _ _ hu hC Z hZ)

end ExactHubbard.Leaf

namespace ExactHubbard

theorem corollary_6_2_of_low (h : proposition_6_1) : corollary_6_2 :=
  fun d => Leaf.low_line (h d)

end ExactHubbard
