-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Node
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

lemma mask_twice (a b : Occupation d L → ℝ) (ψ : Vec d L) :
    weighted (d := d) a (weighted (d := d) b ψ) =
      weighted (d := d) (fun X => a X * b X) ψ := by
  ext X
  simp [weighted,mul_assoc]

/-- Propagate the parent mass through both children. Only the charge
dependence at the actual fork is used in the one-step inequality. -/
theorem iterate_cost (Z : Interaction d) (U a₀ μ : ℝ) (hg : GoodTerms (Z.term L))
    (ψ : Vec d L) (T : LabelTree (Occupation d L)) (ht : Blind (d := d) T)
    (θ : Occupation d L → ℝ) :
    T.leaves (fun w => grand Z U a₀ μ Finset.univ 0 (weighted (d := d) w ψ)) θ ≤
      grand Z U a₀ μ Finset.univ 0 (weighted (d := d) θ ψ) +
        T.nodes (fun β w => ∑ X, ‖weighted (d := d) w ψ X‖^2 * price Z U β X) θ := by
  induction T generalizing θ with
  | leaf => simp [LabelTree.leaves,LabelTree.nodes]
  | fork β l r il ir =>
    obtain ⟨hn,hl,hr⟩ := ht
    have h := node_split (weighted (d := d) θ ψ) β Z U a₀ μ hg hn
    rw [mask_twice,mask_twice] at h
    simp only [Function.comp_apply] at h
    rw [LabelTree.leaves,LabelTree.nodes]
    have h₁ := il hl (fun X => Real.cos (β X) * θ X)
    have h₂ := ir hr (fun X => Real.sin (β X) * θ X)
    linarith only [h,h₁,h₂]

/-- Lemma 5.1 for a full Fock vector and arbitrary finite tree of
occupation-dependent angles. -/
theorem tree_law (d : Dim) : TreeLaw d := by
  intro U _ Z L inst _ hg a₀ μ ψ T ht
  have h := iterate_cost Z U a₀ μ hg ψ T ht (fun _ => 1)
  have hw : weighted (d := d) (fun _ => 1) ψ = ψ := by ext; simp [weighted]
  rw [hw] at h
  exact sub_le_iff_le_add.mpr h

theorem lemma_5_1_proved : lemma_5_1 := tree_law

/-- Summation over an arbitrary finite auxiliary record. The expectation
and localization cost of each outcome use its original squared norm. -/
theorem tree_with_records {ι : Type} [Fintype ι] (Z : Interaction d) {U : ℝ}
    (hU : 4 ≤ U) (hL : Even L) (hg : GoodTerms (Z.term L)) (a₀ μ : ℝ)
    (ψ : ι → Vec d L) (T : LabelTree (Occupation d L)) (ht : Blind (d := d) T) :
    (∑ i, T.leaves (fun w => grand Z U a₀ μ Finset.univ 0 (weighted (d := d) w (ψ i)))
      (fun _ => 1)) -
    (∑ i, T.nodes (fun β w => ∑ X, ‖weighted (d := d) w (ψ i) X‖^2 * price Z U β X)
      (fun _ => 1)) ≤ ∑ i, grand Z U a₀ μ Finset.univ 0 (ψ i) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => tree_law d U hU Z L hL hg a₀ μ (ψ i) T ht

end ExactHubbard
