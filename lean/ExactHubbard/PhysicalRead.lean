-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SectorRead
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

open Join Restore HubbardDoping HubbardCoexistence.Phys.Measurement
open WeakExchange.CellSurface
variable {d : Dim} {L n p l q : ℕ} [NeZero L] [NeZero p]

open MeasureTheory WeakExchange.SpinMeasurementSetup
variable {R w τ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1200000 in
theorem cell_resolution (A : ReadCells .d3 L ι) (K : Cells .d3 L R w)
    (hτ : 0 < τ) (η : ℝ) (g : TJConf (V .d3 L) → ℝ) (ψ : Recorded .d3 L n)
    (Y : Region .d3 L) (empty : Bool) :
    Cubic.meanLabel K η Y empty (A.setup hτ (prepared (numbered ψ) g)) =
      Cubic.meanLabel K η Y empty (A.setup hτ (prepared ψ g)) := by
  let M := A.setup hτ (prepared ψ g)
  let N := A.setup hτ (prepared (numbered ψ) g)
  let F (r : WeakExchange.Pair .d3 L) (Ω : Region .d3 L) :=
    if empty then Outside.untruncEmptyVolume K (2*η) Ω r Y
    else Outside.untruncBadCharge K (2*η) Ω r Y
  refine congrArg (fun h : M.FullLabel → ℝ => ∫ σ, h σ ∂M.fullMeasure)
    (show (fun σ : M.FullLabel => N.fullWeight σ * F (N.fullPair σ) (N.fullOmega σ.1)) =
      (fun σ : M.FullLabel => M.fullWeight σ * F (M.fullPair σ) (M.fullOmega σ.1)) from ?_)
  funext σ
  have ha : N.fullAmp σ = resolve (M.fullAmp σ) :=
    resolve_full A.cell σ.2 (resolve_read A hτ (prepared_eq ψ g) σ.1)
  have hw : N.fullWeight σ = M.fullWeight σ := by
    unfold fullWeight
    rw [ha]
    exact resolve_weight (d := .d3) (n := n) (L := L) (M.fullAmp σ)
  have he : N.fullPair σ = M.fullPair σ := by
    change pauliPair (stdSign _) Finset.univ (M.fullSpinor σ.2) (M.fullSpinor_unit σ.2)
      (N.fullAmp σ) = _
    rw [ha]
    exact resolve_pair (d := .d3) (n := n) (L := L) (stdSign _) Finset.univ
      (M.fullSpinor σ.2) (M.fullSpinor_unit σ.2) (M.fullAmp σ)
  rw [hw,he]
  rfl

theorem read_resolution (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
    (O : Region .d3 L) (F : Cubic.Selection L p l) (K : Cells .d3 L R w)
    (hτ : 0 < τ) (η : ℝ) (g : TJConf (V .d3 L) → ℝ) (ψ : Recorded .d3 L n)
    (Y : Region .d3 L) (empty : Bool) :
    Cubic.readMeanC hp hl hq O F K hτ η ((numbered ψ).waves g) Y empty =
      Cubic.readMeanC hp hl hq O F K hτ η (ψ.waves g) Y empty := by
  exact congrArg (Cubic.jointLaw hq L p l).mean (funext fun z => cell_resolution
    (Cubic.cells hp hl z.2 F (shiftRegion O (shiftSite z.1))) K hτ η g ψ Y empty)

end ExactHubbard.Coherent
