-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MoveMasks
public import ExactHubbard.PriceProof
public import ExactHubbard.LocalToGlobal
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c : ℝ} {i : ℕ} {a : V d L}

def decision (U b c : ℝ) (i : ℕ) (a : V d L) : LabelTree (Occupation d L) :=
  .fork (G.testAngle U b c i a false) .leaf
    (.fork (G.testAngle U b c i a true) .leaf
      (if i = 0 then G.fineTree U a (fun _ => .leaf) else .leaf))

lemma test_blind (U b c : ℝ) (i : ℕ) (a : V d L) (low : Bool) :
    numberOnly (d := d) (G.testAngle U b c i a low) :=
  fun X Y he => congrArg (G.angle U b c i low) (G.u_numberOnly U i a X Y he)

lemma decision_blind (U b c : ℝ) (i : ℕ) (a : V d L) :
    Blind (d := d) (G.decision U b c i a) := by
  refine ⟨G.test_blind _ _ _ _ _ _,trivial,G.test_blind _ _ _ _ _ _,trivial,?_⟩
  by_cases h : i = 0
  · simp only [h,ite_true]
    exact G.fineTree_blind _ _ trivial trivial trivial
  · simp [h,Blind]

lemma sum_labels (i : ℕ) (f : Mark → ℝ) :
    ∑ m ∈ labels i, f m =
      f .full + (f .low + if i = 0 then f .negative + (f .thin + f .high) else f .neither) := by
  have h : (Finset.univ : Finset Mark) =
      {.none,.full,.low,.neither,.thin,.high,.negative} := rfl
  rw [labels,Finset.sum_filter,h]
  by_cases hi : i = 0 <;> simp [admissibleMark,hi]
  ring

lemma decision_leaves (U b c : ℝ) (i : ℕ) (a : V d L)
    (f : (Occupation d L → ℝ) → ℝ) :
    (G.decision U b c i a).leaves f (fun _ => 1) =
      ∑ m ∈ labels i, f (fun X => G.readWeight U b c i m (G.u U X i a)) := by
  rw [sum_labels,decision,LabelTree.leaves,LabelTree.leaves]
  simp only [mul_one,LabelTree.leaves]
  have hlo : (fun X => Real.cos (G.testAngle U b c i a true X) *
      Real.sin (G.testAngle U b c i a false X)) =
      (fun X => G.readWeight U b c i .low (G.u U X i a)) := by
    funext X; exact mul_comm _ _
  have hne : (fun X => Real.sin (G.testAngle U b c i a true X) *
      Real.sin (G.testAngle U b c i a false X)) =
      (fun X => G.readWeight U b c i .neither (G.u U X i a)) := by
    funext X; exact mul_comm _ _
  rw [hlo,hne]
  by_cases hi : i = 0
  · subst i
    simp only [ite_true]
    have h := G.fineTree_leaves U b c a (fun _ => .leaf) f (fun _ => 1)
    simp only [mul_one,LabelTree.leaves] at h
    rw [h]; rfl
  · rw [ite_eq_right hi,ite_eq_right hi]; rfl

def finePrice (Z : Interaction d) (U : ℝ) (a : V d L) (X : Occupation d L) :=
  price Z U (G.fineMask U a false) X +
    Real.sin (G.fineMask U a false X)^2 * price Z U (G.fineMask U a true) X

def expectedPrice (Z : Interaction d) (U b c : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) :=
  price Z U (G.testAngle U b c i a false) X +
    Real.sin (G.testAngle U b c i a false X)^2 * price Z U (G.testAngle U b c i a true) X +
    if i = 0 then (G.readWeight U b c i .neither (G.u U X i a))^2 * G.finePrice Z U a X else 0

lemma norm_weight (θ : Occupation d L → ℝ) (ψ : Vec d L) (X : Occupation d L) :
    ‖weighted (d := d) θ ψ X‖^2 = ‖ψ X‖^2 * θ X^2 := by
  simp [weighted,mul_pow,mul_comm]

lemma decision_nodes (Z : Interaction d) (U b c : ℝ) (i : ℕ) (a : V d L) (ψ : Vec d L) :
    (G.decision U b c i a).nodes
      (fun β θ => ∑ X, ‖weighted (d := d) θ ψ X‖^2 * price Z U β X) (fun _ => 1) =
      ∑ X, ‖ψ X‖^2 * G.expectedPrice Z U b c i a X := by
  by_cases hi : i = 0
  · simp only [decision,ite_eq_left hi,fineTree,LabelTree.nodes,norm_weight,one_pow,
      mul_one,add_zero,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [expectedPrice,ite_eq_left hi,finePrice,readWeight_neither]
    unfold testAngle
    ring
  · simp only [decision,ite_eq_right hi,LabelTree.nodes,norm_weight,one_pow,
      mul_one,add_zero,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [expectedPrice,ite_eq_right hi]; ring

theorem decision_energy (Z : Interaction d) (hg : GoodTerms (Z.term L))
    (U a₀ μ b c : ℝ) (i : ℕ) (a : V d L) (ψ : Vec d L) :
    ∑ m ∈ labels i, grand Z U a₀ μ Finset.univ 0 (G.outcome U b c i a m ψ) ≤
      grand Z U a₀ μ Finset.univ 0 ψ + ∑ X, ‖ψ X‖^2 * G.expectedPrice Z U b c i a X := by
  have hh := iterate_cost Z U a₀ μ hg ψ _ (G.decision_blind U b c i a) (fun _ => 1)
  have he : weighted (d := d) (fun _ => 1) ψ = ψ := by ext; simp [weighted]
  rw [he,G.decision_leaves,G.decision_nodes] at hh
  exact hh

end ExactHubbard.Layout
