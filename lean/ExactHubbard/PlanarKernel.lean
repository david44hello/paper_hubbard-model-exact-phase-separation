-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlainFull
public import ExactHubbard.JointKernel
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
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open SquareTJ.NoReadLaw2D
open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexOrder
variable (P : PartDraw .d2 L p l)
lemma norm_raw (f : CWave .d2 L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    normHoleGamma (d := .d2) (stdSign _) Finset.univ (partLabelSpinor P ω)
      (fun _ : Fin 1 => partLabelAmp P f ω) = partRawDensityMatrix P f ω := by
  have he : holeWeight (fun _ : Fin 1 => partLabelAmp P f ω) = partSpinLabelWeight P f ω := by
    rw [holeWeight,Fin.sum_univ_one]; rfl
  rw [normHoleGamma,he]
  by_cases h : partSpinLabelWeight P f ω = 0
  · ext i j
    simp [h,partRawDensityMatrix,partNormOneHoleAmp]
  rw [ite_eq_right h]
  ext i j
  have hs : ((partSpinLabelWeight P f ω)⁻¹ : ℝ) =
      (1 / Real.sqrt (partSpinLabelWeight P f ω)) * (1 / Real.sqrt (partSpinLabelWeight P f ω)) := by
    rw [one_div,← mul_inv, Real.mul_self_sqrt (partSpinLabelWeight_nonneg P f ω)]
  simp only [Matrix.smul_apply,smul_eq_mul,unnormHoleGamma,Matrix.of_apply,Finset.mem_univ,
    and_self,ite_true,Fin.sum_univ_one,partRawDensityMatrix,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [partNormOneHoleAmp,ite_eq_right h,star_mul',RCLike.star_def,
    Complex.conj_ofReal,hs,Complex.ofReal_mul]
  ring!


lemma raw_weighted (f : Family (Fin n) L) (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    Weighted (raw P f ω) (fun i => partRawPair P (fun x => f x i) ω)
      (mass P f ω) (fun i => partSpinLabelWeight P (fun x => f x i) ω) := by
  refine ⟨rfl,fun _ => rfl,fun _ => rfl,?_⟩
  refine (pauli_split Finset.univ _ (partLabelSpinor_unit P ω)
    (fun i => partLabelAmp P (fun x => f x i) ω)).kernel.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pauliPair_Γ,norm_raw,partRawPair_Γ,holeWeight,Fin.sum_univ_one]
  rfl

def cutPair (f : Family (Fin n) L) (Ω : Region .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :=
  (raw P f ω).truncate (Outside.regionInd Ω) (Outside.regionInd_mem_Icc Ω)

lemma cut_weighted (f : Family (Fin n) L) (Ω : Region .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :
    Weighted (cutPair P f Ω ω) (fun i => partTruncPair P Ω (fun x => f x i) ω)
      (mass P f ω) (fun i => partSpinLabelWeight P (fun x => f x i) ω) :=
  (raw_weighted P f ω).truncate _ _

end PlanarCost

end ExactHubbard.Coherent
