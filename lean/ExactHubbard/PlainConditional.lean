-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlainRegister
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

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open WeakExchange WeakExchange.CellSurface WeakExchange.JointState WeakExchange.ReadingMatch
open WeakExchange.ReadingMatch.Plain SquareTJ SquareTJ.Statements2D
open SquareTJ.NoReadLaw2D
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder Classical
namespace PlanarCost
variable {L p l q n : ℕ} [NeZero L] [NeZero p] {R w τ η θ : ℝ} {f : Family (Fin n) L}
    {P : PartDraw .d2 L p l} {I : Region .d2 L}

/-- The set used to decide whether a cell is full or empty can be tested
directly from the spin labels, including when there is no separate reading. -/
lemma labels_conditional {d : Dim} (M : SpinMeasurementSetup d L)
    (P : M.FullLabel → Pair d L) (hP : ∀ σ, (P σ).Γ = (M.fullPair σ).Γ)
    (hχ : ∀ σ, (P σ).χ = (M.fullPair σ).χ)
    (Ω : M.FullLabel → Region d L) (Ω' : M.LocLabel → Region d L)
    (hΩ : ∀ x, MeasurableSet {σ | x ∈ Ω σ}) (hΩ' : ∀ x, MeasurableSet {σ | x ∈ Ω' σ})
    (he : ∀ σ' σ'' x, x ∈ M.E → (x ∈ Ω (M.join σ' σ'') ↔ x ∈ Ω' σ'))
    (B : Region d L) :
    ConditionalCellMeasurement M.fullMeasure M.locMeasure M.compMeasure M.join M.fullWeight
      M.locWeight P Ω M.locPair Ω' M.E B := by
  let C := M.conditionalCellMeasurement B
  refine ⟨C.weight_nonneg,C.measurable_weight,C.marginal_integrable,C.marginal_eq,
    C.locWeight_integrable,C.measurable_locWeight,C.measurable_join_right,?_,?_,
    C.tower_of_bound,?_,?_,?_⟩
  · refine ⟨?_,?_,hΩ⟩
    · intro x i
      simp_rw [hχ]
      exact C.measurable_full.measurable_χ x i
    · intro i j
      simp_rw [hP]
      exact C.measurable_full.measurable_Γ i j
  · exact ⟨C.measurable_loc.measurable_χ,C.measurable_loc.measurable_Γ,hΩ'⟩
  · intro x y h z hz
    rw [hχ]
    exact C.bloch_determined x y h z hz
  · intro x y _
    ext z
    simp only [Finset.mem_inter]
    exact ⟨fun h => ⟨(he x y z h.2.2).mp h.1,h.2⟩,
      fun h => ⟨(he x y z h.2.2).mpr h.1,h.2⟩⟩
  · intro x
    simp_rw [hP]
    exact C.cond_block_eq x

variable (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Family (Fin n) L) (τ : ℝ)

def extMask (σ : (spinOnly hp hl P I f).LocLabel) : Region .d2 L :=
  Finset.univ.filter fun x =>
    let j := partCellOf P x
    if h : j ∈ partExtCells P I then
      (((σ.2 ⟨j,h⟩).2 ∩ partCell P j).card : ℝ) ≤ τ * (partCell P j).card
    else False

lemma low_meas {α : Type} [MeasurableSpace α] (D : Region .d2 L)
    (k : α → Label (Sites .d2 L)) (hk : Measurable k) :
    MeasurableSet {a | (((k a).2 ∩ D).card : ℝ) ≤ τ * D.card} := by
  let S := {B : Region .d2 L | ((B ∩ D).card : ℝ) ≤ τ * D.card}
  exact (Set.to_countable S).measurableSet.preimage hk.snd

theorem spin_conditional (B : Region .d2 L) :
    let M := spinOnly hp hl P I f
    ConditionalCellMeasurement M.fullMeasure M.locMeasure M.compMeasure M.join M.fullWeight
      M.locWeight (fun σ => raw P f σ.2) (fun σ => partNoReadRegion τ P Finset.univ σ.2)
      M.locPair (extMask hp hl P I f τ) M.E B := by
  intro M
  have hmem (x : Sites .d2 L) (s : M.FullLabel) :
      x ∈ partNoReadRegion τ P Finset.univ s.2 ↔
        (((s.2 (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card:ℝ) ≤
        τ * (partCell P (partCellOf P x)).card :=
    (mem_partNoReadRegion_iff (τ := τ) (P := P) (ω := s.2) (Z := Finset.univ) (x := x) hp hl).trans
      (and_iff_right (Finset.subset_univ _))
  refine labels_conditional M _ (fun σ => (full_gamma hp hl P I f σ).symm)
    (fun _ => rfl) _ _ ?_ ?_ ?_ _
  · intro x
    simp only [hmem]
    exact low_meas τ _ _ ((measurable_pi_apply _).comp measurable_snd)
  · intro x
    simp only [extMask,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases h : partCellOf P x ∈ partExtCells P I
    · simp only [dite_eq_left h]
      exact low_meas τ _ _ ((measurable_pi_apply _).comp measurable_snd)
    · simp [h]
  · intro σ σ' x hx
    have h : partCellOf P x ∈ partExtCells P I := (M.mem_E_iff x).mp hx
    have hj : (M.join σ σ').2 (partCellOf P x) = σ.2 ⟨partCellOf P x,h⟩ :=
      joinSpinLabels_of_mem M.cellsE σ.2 σ'.2 h
    simp only [extMask,Finset.mem_filter,Finset.mem_univ,true_and,dite_eq_left h,
      hmem,hj]


end PlanarCost

end ExactHubbard.Coherent
