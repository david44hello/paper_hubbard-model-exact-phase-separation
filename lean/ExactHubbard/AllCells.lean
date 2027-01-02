-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SuppliedBudget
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

open WeakExchange.CellSurface WeakExchange.Geometry WeakExchange.ReadingMatch
open FixedU.Marginal FixedU.Marginal.RefCells
open MeasureTheory
variable {L p l q n : ℕ} [NeZero L] [NeZero p] {R w τ : ℝ}

omit [NeZero p] in
lemma cell_eq (P : PartDraw .d3 L p l) (j : CellIndex .d3 p) :
    partCell P j = Geometry.cell L p l P j := by
  ext x
  rw [mem_partCell_iff, Geometry.mem_cell_iff]
  rfl

private lemma same_cells {α : Type} [Fintype α] [DecidableEq α]
    {a b : SpinMeasurementSetup.ReadCells .d3 L α}
    (hc : a.cell = b.cell) (he : a.extCells = b.extCells)
    (hp : a.P = b.P) (ht : a.tag = b.tag) : a = b := by
  cases a; cases b; simp_all

lemma complete_cells (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d3 L p l)
    (O : Region .d3 L) (v : V .d3 L) :
    Cubic.cells hp hl P (fun _ => Finset.univ) (shiftRegion O v) =
      snappedReadCells (d := .d3) (validCellParams_iff_cellParams.mpr hp) O v P := by
  let hv := validCellParams_iff_cellParams.mpr hp
  refine same_cells ?_ ?_ ?_ ?_
  · funext x
    change Cubic.index P x = partCellIdx (d := .d3) hv P x
    rw [Cubic.index_iff hp hl,cell_eq,mem_cell_iff_partCellIdx (d := .d3) hv P]
  · change (Finset.univ.filter fun j => partCorner P j ∉ shiftRegion O v) =
       snappedExtCells (d := .d3) O v P
    ext j
    simp only [snappedExtCells,shiftSet_compl,Finset.mem_filter,Finset.mem_compl]
    rfl
  · change Finset.univ.image (partCell P) = Finset.univ.image (Geometry.cell L p l P)
    exact congrArg (fun f => Finset.univ.image f) (funext (cell_eq P))
  · funext D
    change Cubic.tag P D = partCellTag (d := .d3) hv P D
    by_cases h : ∃ i, D = partCell P i
    · rw [Cubic.tag,dite_eq_left h]
      exact (congrArg (partCellTag (d := .d3) hv P) (h.choose_spec.trans (cell_eq P h.choose))
        |>.trans (partCellTag_cell hv P h.choose)).symm
    have h' : ¬∃ i, Geometry.cell L p l P i = D :=
      fun ⟨i,hi⟩ => h ⟨i,(hi.symm.trans (cell_eq P i).symm)⟩
    rw [Cubic.tag,dite_eq_right h,partCellTag,dite_eq_right h']
    funext i
    exact Fin.ext rfl

end ExactHubbard.Coherent
