-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripSite
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U μ B : ℝ}

lemma neighbor_sum (hl : 3 ≤ L) (A : SetOfSites d L) (w : V d L → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then w x else 0) ≤
      2 * (d.toNat:ℝ) * ∑ x ∈ A, w x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hw x)
  have h : (A.filter fun y => (torusGraph d.toNat L).Adj x y).card ≤ 2*d.toNat := by
    rw [← torus_degree _ _ hl x]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  exact_mod_cast h

lemma neighbor_both (hl : 3 ≤ L) (A : SetOfSites d L) (w : V d L → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then w x + w y else 0) ≤
      4 * (d.toNat:ℝ) * ∑ x ∈ A, w x := by
  let g (x y : V d L) := if (torusGraph d.toNat L).Adj x y then w x else 0
  have h (x y : V d L) :
      (if (torusGraph d.toNat L).Adj x y then w x + w y else 0) = g x y + g y x := by
    unfold g
    by_cases h : (torusGraph d.toNat L).Adj x y
    · simp [h,h.symm]
    · simp [h,mt SimpleGraph.Adj.symm h]
  have hg : ∑ x ∈ A, ∑ y ∈ A, g x y ≤ 2 * (d.toNat:ℝ) * ∑ x ∈ A, w x :=
    neighbor_sum hl A w hw
  simp only [h,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => g y x)]
  linarith only [hg]

namespace Strip
variable (T : Strip d L U) (f : Ensemble d L)

lemma link_total (hu : 0 < U) (hr : 1 ≤ polaronR d U) (hl : 3 ≤ L) (A : SetOfSites d L) :
    ∑ x ∈ A, ∑ y ∈ A, link (T.applyTo f) U x y ≤
      (∑ x ∈ A, ∑ y ∈ A, link f U x y) + 4 * (d.toNat:ℝ) * ∑ x ∈ A, T.debit f x := by
  refine le_trans ?_ (add_le_add_right (neighbor_both hl A (T.debit f) (T.debit_nn f)) _)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  split
  · rename_i h; rw [← add_assoc]; exact T.link_change f hu hr h
  · rename_i h; simp [link,h]

end Strip

end ExactHubbard.Join
