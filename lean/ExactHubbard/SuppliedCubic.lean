-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FullReading
public import ExactHubbard.MeshLengths
public import ExactHubbard.NumberCost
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

open FixedU.Marginal FixedU.Marginal.Reference FixedU.Marginal.RefCells
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
open Join GluePrice Restore
variable {C C₀ b w ς ζ τ η η' C₂ U ε : ℝ}

def surfaceCost {L m l k j : ℕ} [NeZero L] (C C₀ C₂ w ς ζ η R : ℝ)
    (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (K : Cells .d3 L R w) (O : Region .d3 L)
    (g : TJConf (V .d3 L) → ℝ) {u : V .d3 L → Occupation .d3 L → ℝ}
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t)) (ψ : Recorded .d3 L k)
    (φ : Recorded .d3 L j) (q : ℕ) :=
  let Y := amplitudes g (numbered ψ).ψ
  let F := ensemble g hu (numbered φ)
  let νe := surfaceMean q O (emptyFraction hp hτ q K η F)
  let νb := surfaceMean q O (badFraction hp hτ q K η F)
  let a := Cube.hotRate .d3 C₀
  let c := Cube.coldRate .d3
  let H := totalBadFactor .d3 w ς ζ 24
  firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
    (Cube.defectRate a c H ς w η) O (recordEmpty hp hτ q K η Y)
    (fun z => recordBeta hp hτ q K η Y z + Cube.surplus R C₂ q Y z) +
    stripRate ς C / w * area q R O +
    secondPrice q R w (totalAreaFactor .d3 24) (emptyRate .d3 24)
      (fullBadRate .d3 w η ς ζ 24) νe νb O + (1/w)*area q R O

def SuppliedAt {Z : Interaction .d3} (H : Contacts Z U b)
    (C C₀ C₂ ε w ς ζ η : ℝ) (hτ : 0 < τ) {q : ℕ} (hq : 2 ≤ q)
    (L : ℕ) [NeZero L] : Prop :=
  let R := polaronR .d3 U
  let l := Exterior.side R
  ∀ K : Cells .d3 L R w, ∀ {m : ℕ} (hp : CellParams L m l),
    ∀ S ⊆ corners .d3 L q,
      let O := S.biUnion (cube q)
      let π := Exterior.law hq m l O
      O.Nonempty → Oᶜ.Nonempty →
      ∀ {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ},
      IsLocalGauge (torusGraph 3 L) g →
      ∀ hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t),
      ∀ v : V .d3 L → ℝ, (∀ x, v x ∈ Set.Icc (0:ℝ) (U/4)) →
      ∀ p ξ : ℝ, Lowest Z U H.a₀ H.m L p → ξ ∈ Set.Icc (0:ℝ) 1 →
      ∀ f f' : Ensemble .d3 L,
      f'.energy Z U H.a₀ H.m Finset.univ 0 ≤ (-p+ξ)*volume .d3 U L →
      ∃ (k j : ℕ) (ψ : Recorded .d3 L k) (φ : Recorded .d3 L j),
        f.RecordedBy ψ ∧ f'.RecordedBy φ ∧
        -p * π.mean (vol .d3 R) - ξ * volume .d3 U L -
          surfaceCost C C₀ C₂ w ς ζ η R (validCellParams_iff_cellParams.mpr hp) hτ K O g hu ψ φ q ≤
          π.mean (denseRhs f Z U H.a₀ H.m ε (272*Dim.d3.toNat) v)

lemma unique_pressure {d : Dim} {L : ℕ} [NeZero L] {Z : Interaction d} {p p' a₀ m : ℝ}
    (hp : 0 < U) (h : Lowest Z U a₀ m L p) (h' : Lowest Z U a₀ m L p') :
    p = p' := by
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hp) _)
  exact neg_injective (mul_right_cancel₀ hv.ne' (IsLeast.unique h h'))

end ExactHubbard.Coherent
