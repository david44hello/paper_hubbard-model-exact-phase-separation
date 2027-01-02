-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinDirection
public import ExactHubbard.FullReading
public import ExactHubbard.ThinSurface
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent.Thin

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open WeakExchange.CellSurface WeakExchange.Geometry WeakExchange.ReadingMatch
open FixedU.Marginal FixedU.Marginal.RefCells
open MeasureTheory
variable {L p l q n : ℕ} [NeZero L] [NeZero p] {R w τ : ℝ}

open HubbardCoexistence.Phys.Measurement


def picked (F : Cubic.Selection L p l) : Selected.Choice .d3 L p l :=
  fun P => (F P).image (partCell P)

lemma picked_covers (F : Cubic.Selection L p l) (O : Region .d3 L)
    (hf : Cubic.Covers F q O) : OnSurface (picked F) q O := by
  intro P i z hz hi
  rw [← cell_eq] at hi ⊢
  exact Finset.mem_image.mpr ⟨i,hf P i ⟨z,hz,hi⟩,rfl⟩

lemma cells_restrict (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d3 L p l)
    (F : Cubic.Selection L p l) (O : Region .d3 L) (v : V .d3 L) :
    Cubic.cells hp hl P F (shiftRegion O v) =
      Restricted.restrict (snappedReadCells (d := .d3) (validCellParams_iff_cellParams.mpr hp) O v P)
        (picked F P) := by
  rw [← complete_cells hp hl P O v]
  have he : Restricted.selection (Finset.univ.image (partCell P)) (picked F P) =
      (F P).image (partCell P) := by
    ext D
    rw [Restricted.selection,Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => Finset.image_mono (partCell P) (Finset.subset_univ (F P)) h)
  simp only [Restricted.restrict,Cubic.cells,he]

set_option maxHeartbeats 1800000 in
/-- The selected three-dimensional cell reading is independent of the
shift of the snapped surface. Its two observables are the same averages
used in the projected estimate. -/
theorem read_selected (F : Cubic.Selection L p l) (hp : CellParams L p l) (hl : 2*l ≤ L) (hq : 2 ≤ q)
    (O : Region .d3 L) (K : Cells .d3 L R w) (hτ : 0 < τ) (η : ℝ)
    (f : TJConf (V .d3 L) → EuclideanSpace ℂ (Fin n)) (a : V .d3 L) (e : Bool) :
    Cubic.readMeanC hp hl hq O F K hτ η (fun i x => f x i)
      (enlarged .d3 L q a) e =
      if e then Selected.recordEmpty (picked F) (validCellParams_iff_cellParams.mpr hp) hτ q K η f a
      else Selected.recordBeta (picked F) (validCellParams_iff_cellParams.mpr hp) hτ q K η f a := by
  let hv := validCellParams_iff_cellParams.mpr hp
  let Y := enlarged .d3 L q a
  let V₀ := fun (r : WeakExchange.Pair .d3 L) (Ω : Region .d3 L) =>
    if e then K.rawEmptyVolume (2*η) r Ω Y else K.rawBadCharge (2*η) r Ω Y
  let X := fun P : PartDraw .d3 L p l =>
    let M := (Restricted.restrict (partReadCells (d := .d3) hv P) (picked F P)).setup hτ (coordAmp f)
    ∫ σ : M.FullLabel, M.fullWeight σ * V₀ (M.fullPair σ) (M.fullOmega σ.1) ∂M.fullMeasure
  have eq (v : V .d3 L) (P : PartDraw .d3 L p l) :
      Cubic.meanLabel K η Y e
        ((Cubic.cells hp hl P F (shiftRegion O v)).setup hτ
          (coordAmp f)) = X P := by
    rw [cells_restrict hp hl P F O v]
    exact Restricted.snappedReadCells_full_integral_eq (picked F P) hτ (coordAmp f) hv O v P V₀
  rw [Cubic.readMeanC,Cubic.jointLaw,Law.mean_prodUniform]
  let π := shiftProdLaw (quarticShiftWeights_valid Dim.d3.toNat hq)
  refine Eq.trans (b := π.mean (fun _ => (∑ P, X P) / (Fintype.card (PartDraw .d3 L p l):ℝ))) ?_ ?_
  · refine congrArg π.mean (funext fun t => ?_)
    exact congrArg (· / (Fintype.card (PartDraw .d3 L p l):ℝ))
      (Finset.sum_congr rfl fun P _ => eq (shiftSite t) P)
  rw [Law.mean_const]
  cases e <;> rfl

end ExactHubbard.Coherent.Thin
