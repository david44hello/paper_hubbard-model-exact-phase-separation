-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarSigns
public import ExactHubbard.WideInputs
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

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]
variable {p l q n : ℕ} [NeZero p] {R μ m τ δ w η b cT cp c₀ C₂ ξ : ℝ}
    {D : WeakExchange.Grid .d2 L q} {W : Window} {K : Cells .d2 L R w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

variable {f g : Family (Fin n) L} {a : Sites .d2 L}

lemma zero_kernel (P : PartDraw .d2 L p l) (f : Family (Fin n) L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) (hz : mass P f ω = 0) :
    (raw P f ω).Γ = 0 := by
  unfold raw Planar.pairMean
  rw [pauliPair_Γ,normHoleGamma]
  exact if_pos hz

lemma Moves.mass_eq (h : Moves a f g) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    mass P g ω = mass (shiftPartDraw a P) f (shiftLabel a ω) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c,hc,he⟩ := h i
  rw [he,partSpinLabelWeight_smul P hc,partSpinLabelWeight_translateWaveC hp hl]

lemma Moves.kernel_eq (h : Moves a f g) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (x y : Sites .d2 L) (i j : Fin 2) :
    (raw P g ω).Γ (x,i) (y,j) =
      (raw (shiftPartDraw a P) f (shiftLabel a ω)).Γ (x+a,i) (y+a,j) := by
  let P' := shiftPartDraw a P
  let ω' := shiftLabel a ω
  have hm := h.mass_eq hp hl P ω
  by_cases hz : mass P g ω = 0
  · rw [zero_kernel P g ω hz,zero_kernel _ _ _ (hm.symm.trans hz)]
    rfl
  have h1 := congrArg (fun A : Kernel .d2 L => A (x,i) (y,j)) (raw_weighted P g ω).kernel
  have h2 := congrArg (fun A : Kernel .d2 L => A (x+a,i) (y+a,j)) (raw_weighted P' f ω').kernel
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,partRawPair_Γ] at h1 h2
  apply mul_left_cancel₀ (show (mass P g ω : ℂ) ≠ 0 by exact_mod_cast hz)
  refine h1.trans ?_
  rw [hm]
  refine Eq.trans ?_ h2.symm
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨c,hc,he⟩ := h k
  rw [he,partSpinLabelWeight_smul P hc,partRawDensityMatrix_smul P hc,
    partSpinLabelWeight_translateWaveC hp hl,partRawDensityMatrix_translateWaveC hp hl]

lemma Moves.excess_eq (h : Moves a f g) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hd : q ∣ L) (W : Window) (R : ℝ) (ha : a ∈ corners .d2 L q) :
    familyExcess p l q W R g 0 = familyExcess p l q W R f a := by
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c,hc,he⟩ := h i
  rw [he,D_pos_physC_smul W R hc]
  exact D_pos_physC_translateWaveC hp hl hd W R _ ha

end PlanarCost

end ExactHubbard.Coherent
