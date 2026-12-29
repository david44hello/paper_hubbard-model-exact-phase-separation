-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarLayerDefs
public import ExactHubbard.PlanarCorner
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
variable {p l p₁ l₁ q : ℕ} [NeZero p] [NeZero p₁] {R τ δ w μ : ℝ}
    {f : CWave .d2 L} {B : Region .d2 L}

variable {n : ℕ}

def familyPrice (p l : ℕ) [NeZero p] (W : Window) (q : ℕ) (R μ δ τ : ℝ)
    (Z Ur : Region .d2 L) (f : Family (Fin n) L) (I : Region .d2 L) :=
  familyMean p l f fun P ω =>
    reducedPrice W R μ δ Iᶜ (Absorb.psiHot q Ur) (Absorb.psiHot_mem_Icc q Ur)
      (cutPair P f (mask τ P Z ω) ω)

lemma cost_integral (P : PartDraw .d2 L p l) (W : Window) (R μ δ τ : ℝ)
    (Z A : Region .d2 L) (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (g : CWave .d2 L) :
    Integrable (fun ω => partSpinLabelWeight P g ω *
      reducedPrice W R μ δ A u hu (partTruncPair P (mask τ P Z ω) g ω))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  have ht := masked_integrable τ P Z g u hu W R μ A
  refine ((ht.2.2.2.const_mul (1-δ)).add (ht.2.1.const_mul (δ/4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.add_apply,reducedPrice]
  have he (a : WeakExchange.Pair .d2 L) : Absorb.scalePair a u hu = Outside.scalePair a u hu := rfl
  rw [he]
  ring

theorem price_split (p l : ℕ) [NeZero p] (W : Window) (q : ℕ) (R μ δ τ : ℝ)
    (Z Ur : Region .d2 L) (f : Family (Fin n) L) (I : Region .d2 L) :
    familyPrice p l W q R μ δ τ Z Ur f I =
      ∑ i, partSingleMean2DC p l (fun x => f x i) (fun P ω =>
        reducedPrice W R μ δ Iᶜ (Absorb.psiHot q Ur) (Absorb.psiHot_mem_Icc q Ur)
          (partTruncPair P (mask τ P Z ω) (fun x => f x i) ω)) := by
  unfold familyPrice familyMean partSingleMean2DC
  rw [← Law.mean_sum]
  refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
  erw [← integral_finsetSum _ (fun i _ => cost_integral P W R μ δ τ Z Iᶜ
    (Absorb.psiHot q Ur) (Absorb.psiHot_mem_Icc q Ur) (fun x => f x i))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hh := (cut_weighted P f (mask τ P Z ω) ω).scale (Absorb.psiHot q Ur) (Absorb.psiHot_mem_Icc q Ur)
  dsimp only [reducedPrice]
  rw [mul_add,mul_left_comm _ (1-δ),mul_left_comm _ (δ/4),hh.q,hh.excess,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem two_prices (W : Window) (q : ℕ) (R μ δ τ : ℝ)
    (Z Ur : Region .d2 L) (f : Family (Fin n) L) (I : Region .d2 L) :
    (∑ i, twoPrice p p₁ l l₁ q W R μ δ τ Z Ur (fun x => f x i) I) =
      1/2 * familyPrice p l W q R μ δ τ Z Ur f I +
      1/2 * familyPrice p₁ l₁ W q R μ δ τ Z Ur f I := by
  rw [price_split,price_split]
  simp only [twoPrice,noReadLabelMean2DC,pairAt,Finset.sum_add_distrib,Finset.mul_sum]

end PlanarCost

end ExactHubbard.Coherent
