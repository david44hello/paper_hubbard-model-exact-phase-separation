-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarPrice
public import ExactHubbard.WeightedRead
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

open Join Restore
variable {n : ℕ}

def layerPrice (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁] (W : Window) (q : ℕ) (R μ δ τ : ℝ)
    (Z Ur : Region .d2 L) (F : Family (Fin n) L) (I : Region .d2 L) :=
  1/2 * familyPrice p l W q R μ δ τ Z Ur F I +
  1/2 * familyPrice p₁ l₁ W q R μ δ τ Z Ur F I

set_option maxHeartbeats 1600000 in
theorem register_layer (W : Window) (q : ℕ) (R m μ δ τ : ℝ)
    (π : WeakExchange.Law (Region .d2 L)) (Ur B A : Region .d2 L) {F : Family (Fin n) L}
    (hn : nsq F = 1) (N : Fin n → ℝ) :
    let ψt := Absorb.psiTildeHot q Ur
    let s := (q:ℝ)/R
    (∀ i, π.mean (twoPrice p p₁ l l₁ q W R μ δ τ Bᶜ Ur (coord F i)) +
      Outside.weightedKinetic .d2 R ψt (coord F i) - m * Outside.weightedOccupation ψt (coord F i) +
      ((1/441:ℝ)/4) * ∑ Q ∈ A, D_pos_physC p₁ l₁ q W R (coord F i) Q ≤
      π.mean (fun I => Flex.activeExterior .d2 R m Iᶜ Bᶜ (coord F i)) +
      reductionCost δ s * N i + (8*(L:ℝ)/R^2)*nsq (coord F i)) →
    π.mean (layerPrice p p₁ l l₁ W q R μ δ τ Bᶜ Ur F) +
      Outside.weightedKinetic .d2 R ψt F - m * Outside.weightedOccupation ψt F +
      ((1/441:ℝ)/4) * ∑ Q ∈ A, familyExcess p₁ l₁ q W R F Q ≤
      π.mean (fun I => ∑ i, Flex.activeExterior .d2 R m Iᶜ Bᶜ (coord F i)) +
      reductionCost δ s * (∑ i, N i) + (8*(L:ℝ)/R^2) := by
  intro ψt s h
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  have he (I : Region .d2 L) : layerPrice p p₁ l l₁ W q R μ δ τ Bᶜ Ur F I =
      ∑ i, twoPrice p p₁ l l₁ q W R μ δ τ Bᶜ Ur (coord F i) I := (two_prices ..).symm
  have hd : (∑ Q ∈ A, familyExcess p₁ l₁ q W R F Q) =
      ∑ i, ∑ Q ∈ A, D_pos_physC p₁ l₁ q W R (coord F i) Q := Finset.sum_comm
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    weight_kinetic,weight_occupation,sum_mass,hn,mul_one] at H
  rw [show layerPrice p p₁ l l₁ W q R μ δ τ Bᶜ Ur F = _ from funext he,Law.mean_sum,Law.mean_sum,hd]
  exact H

end PlanarCost

end ExactHubbard.Coherent
