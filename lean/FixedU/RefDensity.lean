-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefEmpty
public import FixedU.ReferenceLoad
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open WeakExchange.Geometry CellSurface GlueAverage
namespace Marginal.RefCells
variable {d : Dim} {L q m l k h : ℕ} [NeZero L] {R w τ η η' A ς ζ J b ξ : ℝ}
  {S O : Region d L} {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}


/-- Phase-correct translations of the physical reference state. -/
def ensemble (g : TJConf (V d L) → ℝ) (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (φ : Recorded d L k) : Family d L k :=
  fun t => amplitudes g (φ.shift hu t).ψ

end Marginal.RefCells
end FixedU
