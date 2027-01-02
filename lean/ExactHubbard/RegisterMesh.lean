-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.FlexMatchBeta
public import ExactHubbard.MeanDefect
public import ExactHubbard.RegisterReduction
public import FixedU.PlacementEstimate
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open WeakExchange.Geometry ReadingMatch JointState
open Outside (unifSiteLaw untruncBadCharge)
variable {m : ℕ} {τ R w : ℝ}

theorem mesh_spin (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : TJConf (Sites d L) → EuclideanSpace ℂ ι)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ))
    (Φ : WeakExchange.Pair d L → ℝ) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (coordAmp f)
    let v := jitterV hp ω
    let g : ι → CWave d L := fun i => (M.postRead s i).ofLp
    SpinMatch
      (fun p => mixWeight l v g p * Φ (mixPair l v g p))
      (fun q => M.fullWeight (s, q) * Φ (M.fullPair (s, q))) := by
  intro inst M v g
  let e := padCellIdx (d := d.toNat) (m := m) L
  have he : Function.Injective e := padCellIdx_injective hp
  have hi : Flex.cellIdx l v = e ∘ M.cell := jitter_cellIdx_eq_partCellIdx (d := d) hp ω
  apply Flex.Pad.transport he
  intro q b
  let p := Flex.Pad.join he (q, b)
  have hc : labelSpinor d L l v p = M.fullSpinor q := by
    funext x
    have hx : p (Flex.cellIdx l v x) = q (M.cell x) :=
      (congrArg p (congrFun hi x)).trans (Flex.Pad.join_left he q b (M.cell x))
    exact congrArg (fun r : Label (Sites d L) => conjDirVec r.1) hx
  have ha (i : ι) (X : Finset (Sites d L)) :
      labelList l v g p i X = if Flex.Pad.Good b then M.fullAmp (s, q) i X else 0 := by
    rw [labelList,labelAmp,hi]
    exact Flex.Pad.ampl_join he M.cell X q b (holeVec (g i) X)
  change mixWeight l v g p * Φ (mixPair l v g p) = _
  by_cases hb : Flex.Pad.Good b
  · have hF : labelList l v g p = M.fullAmp (s, q) := by
      funext i X
      rw [ha,ite_eq_left hb]
    rw [ite_eq_left hb,mixWeight,hF]
    have ht : mixPair l v g p = M.fullPair (s,q) := by
      unfold mixPair SpinMeasurementSetup.fullPair
      dsimp only
      rw [hF]
      congr 1
    rw [ht]
    rfl
  simp [mixWeight,holeWeight,ha,hb]

theorem mesh_read (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (ω : PartSample d.toNat L m l) (f : TJConf (Sites d L) → EuclideanSpace ℂ ι)
    (s : ↥(partReadCells (d := d) hp ω).P → ZMod (Reading.torusReadWindows τ)) :
    let _ : Mesh := jitterMesh hp ω
    let M := (partReadCells (d := d) hp ω).setup hτ (coordAmp f)
    let v := jitterV hp ω
    let t := jitterOutcomeEquiv d τ hp ω s
    mixRead l τ Finset.univ v t (coord f) = (fun i : ι => (M.postRead s i).ofLp) ∧
      lowExchangeRegion d L l τ v Finset.univ t = M.fullOmega s := by
  intro inst M v t
  constructor
  · funext i
    exact (jitter_reading hp hτ ω (coord f i) Finset.univ s).1
  have h := (jitter_reading hp hτ ω (0 : CWave d L) Finset.univ s).2
  rw [Finset.inter_univ] at h
  exact h

end ExactHubbard.Coherent
