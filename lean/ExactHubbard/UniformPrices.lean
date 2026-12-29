-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PricedAverage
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

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open HubbardTexture (sq2)
open WeakExchange.Geometry Join Restore
variable {d : Dim} {L l : ℕ} [NeZero L] {U C₀ ε p a₀ D : ℝ}
  {Z : Interaction d} {g : TJConf (V d L) → ℝ} {f f' : Ensemble d L}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B W : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']
open CellSurface GlueAverage CrudeApply.Strip
variable {q b n j : ℕ} {O : Region d L} {a : V d L → Occupation d L → ℝ}

lemma price_monotone (s : Side I τ P ι κ) (K : Cells d L R w)
    (O : Region d L) (C₀ ς ζ η : ℝ) (q kc : ℕ) (hr : 0 < R) (he : ε ≤ 1) :
    firstCharge s K O C₀ ε ς ζ η q kc ≤ firstCharge s K O C₀ 1 ς ζ η q kc := by
  unfold firstCharge
  dsimp only
  have h : hotArea d C₀ ε ≤ hotArea d C₀ 1 := by
    unfold hotArea
    have hn : 0 ≤ hotSlabVolConst d := by unfold hotSlabVolConst; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold clipCost; linarith only [he]) hn) (by positivity)
  gcongr

lemma price_uniform (hq : 2 ≤ q) (hp : CellParams L b l) (K K' : Cells d L R w)
    (O : Region d L) (C₀ ς ζ η τ : ℝ) (hg : ∀ x, g x * g x = 1)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (a t)) (ψ : Recorded d L n) (φ : Recorded d L j)
    (hn : ∀ z : GlueAverage.Draw d L q b l,
      (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) (hr : 0 < R) (he : ε ≤ 1) :
    FixedU.Marginal.meanCharge hq hp K K' O C₀ ε ς ζ η τ hg hu ψ φ hn ≤
    FixedU.Marginal.meanCharge hq hp K K' O C₀ 1 ς ζ η τ hg hu ψ φ hn := by
  apply Law.mean_le
  intro z _
  apply Law.mean_le
  intro t _
  unfold FixedU.Marginal.drawCharge
  exact add_le_add (price_monotone _ _ _ _ _ _ _ _ _ hr he) le_rfl

end ExactHubbard.Coherent
