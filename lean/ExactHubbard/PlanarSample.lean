-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarSingle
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

variable {p₁ l₁ : ℕ} [NeZero p₁]

def halfTable (A B : SpinTable .d2 L) :=
  SpinTable.combine (uniformLaw Bool) (fun i => if i then A else B)

lemma halves (A B : SpinTable .d2 L) (v : SpinRow .d2 L → ℝ) :
    (halfTable A B).avg v = 1/2*A.avg v + 1/2*B.avg v := by
  rw [halfTable,SpinTable.avg_combine]
  simp [uniformLaw,Law.mean]

structure Sample (T : SpinTable .d2 L) (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁]
    (F : Family (Fin n) L) (Z : Region .d2 L) (K : Cells .d2 L R w)
    (W : Window) (μ δ τ η : ℝ) : Prop where
  positions : ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2
  loss : ∀ Y, T.avg (fun e => e.loss Finset.univ Y) =
    1/2 * familyMean p l F (lostAt p l F τ Y) + 1/2 * familyMean p₁ l₁ F (lostAt p₁ l₁ F τ Y)
  bad : ∀ z, labelBad p l q K τ η F z ≤ 2 * T.avg (fun e => e.bad K η (enlarged .d2 L q z))
  empty : ∀ z, labelEmpty p l q K τ η F z ≤ 2 * T.avg (fun e => e.empty K η (enlarged .d2 L q z))
  layer : ∀ A I, T.avg (fun e => e.bill W q R μ δ Z A I) = layerPrice p p₁ l l₁ W q R μ δ τ Z A F I

theorem spin_sample (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (hf : nsq F = 1)
    (Z : Region .d2 L) (K : Cells .d2 L R w) (W : Window) (μ δ τ η : ℝ) :
    ∃ T : SpinTable .d2 L, Sample T p p₁ l l₁ q F Z K W μ δ τ η := by
  obtain ⟨A,hA⟩ := single_sample p l q hf Z K W μ δ τ η
  obtain ⟨B,hB⟩ := single_sample p₁ l₁ q hf Z K W μ δ τ η
  refine ⟨halfTable A B,?_,?_,?_,?_,?_⟩
  · intro u
    rw [halves,hA.positions,hB.positions]
    ring
  · intro Y
    rw [halves,hA.loss,hB.loss]
  · intro z
    rw [halves,hA.bad,hB.bad]
    linarith only [labelBad_nonneg p₁ l₁ q K τ η F z]
  · intro z
    rw [halves,hA.empty,hB.empty]
    linarith only [labelEmpty_nonneg p₁ l₁ q K τ η F z]
  · intro U I
    rw [halves,hA.layer,hB.layer]
    rfl

end PlanarCost

end ExactHubbard.Coherent
