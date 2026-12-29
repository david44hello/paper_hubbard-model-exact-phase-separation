-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TerminalSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s t : G.Record} {i : ℕ} {a : V d L}

def vacantBatch (s : G.Record) (i : ℕ) (A : SetOfSites d L) : Prop :=
  i ≤ G.k ∧ A ⊆ G.centers i ∧ ∀ x ∈ A, G.tag s i x = .none

lemma vacant_next (h : G.next s i a) : G.vacantBatch s (i-1) (G.children i a) := by
  obtain ⟨hi,hp,ha,_,hn⟩ := G.event h
  refine ⟨by omega,Finset.inter_subset_left,?_⟩
  intro x hx
  by_contra he
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hx
  exact hn ⟨hp,x,hy,hy',he⟩

lemma fold_record (f : G.Record → ℝ)
    (hf : ∀ s : G.Record, ∀ i A, G.vacantBatch s i A → ∑ t ∈ G.batch s i A, f t ≤ f s)
    {s : G.Record} (hs : G.reached s) : ∑ t ∈ G.belowLeaves s, f t ≤ f s := by
  classical
  by_cases h : ∃ i a, G.next s i a
  · obtain ⟨i,a,h⟩ := h
    rw [G.branches_sum h]
    refine (Finset.sum_le_sum fun t ht => ?_).trans (hf _ _ _ (G.vacant_next h))
    have he := (G.next_batch h).mpr ht
    have hr : G.reached t := by
      obtain ⟨u,hu,hp⟩ := hs
      exact ⟨u,hu,hp.tail he⟩
    exact fold_record f hf hr
  · push Not at h
    have she : G.belowLeaves s = {s} := by
      ext t
      rw [belowLeaves,Finset.mem_filter,Finset.mem_singleton]
      constructor
      · intro ht
        rcases G.first_advance ht.2 with e|⟨u,⟨i,a,h',_⟩,_⟩
        · exact e.symm
        · exact (h i a h').elim
      · rintro rfl
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs,h⟩,.refl⟩
    rw [she,Finset.sum_singleton]
termination_by Fintype.card (Fin (G.k+1) × V d L) - (G.readSet s).card
decreasing_by
  have := G.next_size he
  have := Finset.card_le_univ (G.readSet t)
  omega

theorem tree_sum (f : G.Record → ℝ)
    (hf : ∀ s : G.Record, ∀ i A, G.vacantBatch s i A → ∑ t ∈ G.batch s i A, f t ≤ f s) :
    ∑ t ∈ G.leaves, f t ≤ f (fun _ _ => .none) := by
  rw [G.start_sum]
  have hv : G.vacantBatch (fun _ _ => .none) G.k (G.centers G.k) :=
    ⟨le_rfl,Finset.Subset.refl _,fun _ _ => by simp [tag]⟩
  refine (Finset.sum_le_sum fun t ht => ?_).trans (hf _ _ _ hv)
  exact G.fold_record f hf ⟨t,(G.batch_iff _ _ _ _).mp ht,.refl⟩

end ExactHubbard.Layout
