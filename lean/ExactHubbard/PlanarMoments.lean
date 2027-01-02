-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarPosterior
public import ExactHubbard.PlanarTrace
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
open WeakExchange.ReadingMatch FixedU.Marginal
variable {p l q n : ℕ} [NeZero p] {R μ τ δ w η : ℝ}
    {W : Window} {K : Cells .d2 L R w} {F : Family (Fin n) L}
    {Z : Region .d2 L}

abbrev Moment (L p l : ℕ) [NeZero L] := PartDraw .d2 L p l → Labels L p → ℝ

def FiniteMean (f : Family (Fin n) L) (v : Moment L p l) : Prop :=
  ∀ P, Integrable (fun ω => mass P f ω * v P ω) (allMeasure (Sites .d2 L) (CellIndex .d2 p))

/-- A positive finite sample for each partition, combined using the same
uniform distribution as the two-scale comparison. -/
theorem exact_samples {ι : Type} [Fintype ι] (hf : nsq F = 1) (τ : ℝ)
    (v : ι → Moment L p l) (hi : ∀ j, FiniteMean F (v j))
    (u : ι → SpinRow .d2 L → ℝ)
    (he : ∀ j P ω (hp : 0 < mass P F ω), u j (spinRow P F ω τ hp) = v j P ω) :
    ∃ T : SpinTable .d2 L, ∀ j, T.avg (u j) = familyMean p l F (v j) := by
  let ν := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  have ht (P : PartDraw .d2 L p l) : ∃ T : SpinTable .d2 L,
      ∀ j, T.avg (u j) = ∫ ω, mass P F ω * v j P ω ∂ν := by
    have hm : Measurable (mass P F) :=
      Finset.measurable_sum _ fun i _ => measurable_partSpinLabelWeight P (coord F i)
    have hi' := fun i => integral_partSpinLabelWeight P (fun x => F x i)
    have hw : Integrable (mass P F) ν := integrable_finsetSum _ fun i _ => (hi' i).1
    have h1 : (∫ ω, mass P F ω ∂ν) = 1 := by
      unfold mass
      rw [integral_finsetSum _ fun i _ => (hi' i).1]
      exact (Finset.sum_congr rfl fun i _ => (hi' i).2).trans ((sum_mass F).trans hf)
    obtain ⟨k,ρ,z,hz,h⟩ := Moments.weighted_law hm (mass_nonneg P F) hw h1
      (fun j => v j P) (fun j => hi j P)
    refine ⟨⟨k,ρ,fun i => spinRow P F (z i) τ (hz i)⟩,fun j => ?_⟩
    simp only [SpinTable.avg,he]
    exact h j
  choose T hT using ht
  refine ⟨SpinTable.combine (uniformLaw _) T,fun j => ?_⟩
  rw [SpinTable.avg_combine]
  exact congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => hT P j)

lemma empty_integral (K : Cells .d2 L R w) (τ η : ℝ) (Y : Region .d2 L)
    (P : PartDraw .d2 L p l) (f : Family (Fin n) L) :
    Integrable (fun ω => mass P f ω *
      untruncEmptyVolume K η (partNoReadRegion τ P Finset.univ ω) (raw P f ω) Y)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  simp_rw [untruncEmptyVolume_eq_rawEmptyVolume]
  unfold Cells.rawEmptyVolume
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun z _ => ?_
  refine integrable_part_by_region τ P Finset.univ
    (fun Ω ω => mass P f ω *
      (if (raw P f ω).emptyAt Ω R η (K.large z) then vol .d2 R (K.box z) else 0)) fun Ω => ?_
  have h := raw_measurable P f Ω
  refine integrable_mass_bounded P f
    (Measurable.ite (h.measurableSet_emptyAt R η (K.large z)) measurable_const measurable_const)
    (M := |vol .d2 R (K.box z)|) fun ω => ?_
  split
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

def priceMoment (p l : ℕ) [NeZero p] (F : Family (Fin n) L) (W : Window) (q : ℕ)
    (R μ δ τ : ℝ) (Z A I : Region .d2 L) : Moment L p l := fun P ω =>
  reducedPrice W R μ δ Iᶜ (Absorb.psiHot q A) (Absorb.psiHot_mem_Icc q A)
    (cutPair P F (mask τ P Z ω) ω)

theorem finite_price (p l : ℕ) [NeZero p] (F : Family (Fin n) L) (W : Window) (q : ℕ)
    (R μ δ τ : ℝ) (Z A I : Region .d2 L) :
    FiniteMean F (priceMoment p l F W q R μ δ τ Z A I) := by
  intro P
  have h := integrable_finsetSum Finset.univ fun i _ => cost_integral P W R μ δ τ Z Iᶜ
    (Absorb.psiHot q A) (Absorb.psiHot_mem_Icc q A) (fun x => F x i)
  refine h.congr (Filter.Eventually.of_forall fun ω => ?_)
  have hh := (cut_weighted P F (mask τ P Z ω) ω).scale (Absorb.psiHot q A) (Absorb.psiHot_mem_Icc q A)
  symm
  dsimp only [priceMoment,reducedPrice]
  rw [mul_add,mul_left_comm _ (1-δ),mul_left_comm _ (δ/4),hh.q,hh.excess,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end PlanarCost

end ExactHubbard.Coherent
