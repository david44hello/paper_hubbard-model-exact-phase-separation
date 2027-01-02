-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ExchangeZ
public import SquareTJ.Statements2D
public import WeakExchange.ExteriorLengths
public import WeakExchange.SmoothLabels
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadOutside2D SquareTJ.Leaf2D
open HubbardCoexistence.Phys HubbardSurface HubbardDoping.Spin HubbardDoping.Body MeasureTheory
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure

/-- The auxiliary label can record any finite measurement history.
The components are unnormalized. Coherence within a component is retained. -/
structure Recorded (d : Dim) (L : ℕ) [NeZero L] (n : ℕ) where
  ψ : Fin n → Vec d L
  projected : ∀ i, ψ i ∈ projectedSpace (V d L)
  unit : ∑ i, ‖ψ i‖^2 = 1

namespace Recorded
variable {d : Dim} {L n : ℕ} [NeZero L]

def pure (x : Vec d L) (hx : x ∈ projectedSpace (V d L)) (hu : ‖x‖ = 1) :
    Recorded d L 1 := ⟨fun _ => x,fun _ => hx,by simp [hu]⟩

def waves (f : Recorded d L n) (g : TJConf (V d L) → ℝ) (i : Fin n) : ComplexWave d L :=
  LocalGauge.gauged g (f.ψ i)

end Recorded

namespace Cubic
variable {L p l q n : ℕ} [NeZero L] [NeZero p]

def index (P : PartDraw .d3 L p l) (x : Sites .d3 L) : CellIndex .d3 p :=
  if h : ∃ i, x ∈ partCell P i then h.choose else fun _ => 0

lemma index_iff (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d3 L p l)
    (x : Sites .d3 L) (i : CellIndex .d3 p) : index P x = i ↔ x ∈ partCell P i := by
  have he : ∃ j, x ∈ partCell P j := by
    have hx : x ∈ (Finset.univ : Finset (CellIndex .d3 p)).biUnion (partCell P) :=
      (biUnion_partCell hp hl P).symm ▸ Finset.mem_univ x
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j,hj⟩
  rw [index,dite_eq_left he]
  constructor
  · rintro rfl
    exact he.choose_spec
  · intro hx
    by_contra hne
    exact Finset.disjoint_left.mp
      (partCell_pairwiseDisjoint hp hl P (Finset.mem_univ _) (Finset.mem_univ _) hne)
      he.choose_spec hx

/-- The cells to read are chosen from the partition before the displacement
of the joining surface. The reference input uses all cells. -/
abbrev Selection (L p l : ℕ) := PartDraw .d3 L p l → Finset (CellIndex .d3 p)

def Covers (F : Selection L p l) (q : ℕ) (O : Region .d3 L) : Prop :=
  ∀ P i, (∃ Q ∈ surfaceCubes .d3 q O, (partCell P i ∩ cube q Q).Nonempty) → i ∈ F P

def tag (P : PartDraw .d3 L p l) (S : Region .d3 L) : CellIndex .d3 p :=
  if h : ∃ i, S = partCell P i then h.choose else fun _ => 0

/-- The same PartDraw determines the measured fibers and the boundary.
U is the shifted region before snapping. -/
def cells (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d3 L p l)
    (F : Selection L p l) (U : Region .d3 L) :
    SpinMeasurementSetup.ReadCells .d3 L (CellIndex .d3 p) where
  cell := index P
  extCells := Finset.univ.filter fun i => partCorner P i ∉ U
  P := (F P).image (partCell P)
  tag := tag P
  fiber S hS x := by
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hS
    have he : ∃ j, S = partCell P j := ⟨i,hi.symm⟩
    rw [tag,dite_eq_left he,eq_comm (a := he.choose),index_iff hp hl P x,← he.choose_spec]

theorem exterior_eq (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d3 L p l)
    (F : Selection L p l) (O : Region .d3 L) (v : Sites .d3 L) :
    (cells hp hl P F (shiftRegion O v)).extRegion = (snappedBoundary p l O v P)ᶜ := by
  ext x
  have hs : x ∈ snappedBoundary p l O v P ↔ partCorner P (index P x) ∈ shiftRegion O v := by
    simp only [snappedBoundary,snapRegion,Finset.mem_biUnion,Finset.mem_filter,
      Finset.mem_univ,true_and,← index_iff hp hl P x]
    simp
  rw [Finset.mem_compl,hs]
  simp [SpinMeasurementSetup.ReadCells.extRegion,cells]

def jointLaw (hq : 2 ≤ q) (L p l : ℕ) [NeZero L] :=
  (shiftProdLaw (quarticShiftWeights_valid Dim.d3.toNat hq)).prodUniform (PartDraw .d3 L p l)

theorem surface_marginal (hq : 2 ≤ q) (p l : ℕ) (O : Region .d3 L)
    (f : Region .d3 L → ℝ) :
    (Exterior.law hq p l O).mean f =
      (jointLaw hq L p l).mean fun z => f (snappedBoundary p l O (shiftSite z.1) z.2) :=
  Law.mean_map _ _ _

def meanLabel {R w : ℝ} (K : Cells .d3 L R w) (η : ℝ)
    (Y : Region .d3 L) (empty : Bool) (M : SpinMeasurementSetup .d3 L) : ℝ :=
  ∫ σ, M.fullWeight σ *
    (if empty then Outside.untruncEmptyVolume K (2*η) (M.fullOmega σ.1) (M.fullPair σ) Y
     else Outside.untruncBadCharge K (2*η) (M.fullOmega σ.1) (M.fullPair σ) Y)
    ∂M.fullMeasure

def readMeanC {R w τ : ℝ} (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
    (O : Region .d3 L) (F : Selection L p l) (K : Cells .d3 L R w)
    (hτ : 0 < τ) (η : ℝ) (f : Fin n → ComplexWave .d3 L) (Y : Region .d3 L) (empty : Bool) : ℝ :=
  (jointLaw hq L p l).mean fun z =>
    let A := cells hp hl z.2 F (shiftRegion O (shiftSite z.1))
    meanLabel K η Y empty (A.setup hτ (fun i => WithLp.toLp 2 (f i)))

def meanRef {R w τ : ℝ} (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
    (O : Region .d3 L) (K : Cells .d3 L R w) (hτ : 0 < τ) (η : ℝ)
    (g : TJConf (V .d3 L) → ℝ) (u : V .d3 L → Occupation .d3 L → ℝ)
    (φ : Recorded .d3 L n) (empty : Bool) : ℝ :=
  let Y := enlarged .d3 L q 0
  (Outside.unifSiteLaw .d3 L).mean fun t =>
    readMeanC hp hl hq O (fun _ => Finset.univ) K hτ η
      (fun i => LocalGauge.gauged g (Spin.pull (Spin.shiftO (d := .d3) t) (u t) (φ.ψ i))) Y empty /
      vol .d3 R Y

end Cubic

end FixedU
