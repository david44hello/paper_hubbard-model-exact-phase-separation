-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BatchTree
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s t : G.Record} {j : ℕ} {x : V d L} {A : SetOfSites d L}

lemma batch_empty (s : G.Record) (j : ℕ) : G.batch s j ∅ = {s} := by
  ext t
  rw [G.batch_iff,Finset.mem_singleton]
  simp only [assign,Finset.notMem_empty,and_false,ite_false]
  exact ⟨fun h => funext fun i => funext (h i),fun h => by subst t; simp⟩

lemma batch_insert (hx : x ∉ A) :
    G.batch s j (insert x A) = (G.batch s j {x}).biUnion (fun u => G.batch u j A) := by
  ext t
  rw [G.batch_iff,Finset.mem_biUnion]
  constructor
  · intro ht
    let u : G.Record := fun i y => if i.val = j ∧ y = x then t i y else s i y
    refine ⟨u,(G.batch_iff _ _ _ _).mpr ?_,(G.batch_iff _ _ _ _).mpr ?_⟩
    · intro i y
      simp only [u,Finset.mem_singleton]
      have h := ht i y
      simp only [Finset.mem_insert] at h
      split_ifs at h ⊢ <;> first | assumption | rfl | grind
    · intro i y
      unfold u
      have h := ht i y
      simp only [Finset.mem_insert] at h
      split_ifs at h ⊢ <;> first | assumption | rfl | grind
  · rintro ⟨u,hu,ht⟩ i y
    have h₁ := (G.batch_iff _ _ _ _).mp hu i y
    have h₂ := (G.batch_iff _ _ _ _).mp ht i y
    simp only [Finset.mem_singleton] at h₁
    simp only [Finset.mem_insert]
    split_ifs at h₁ h₂ ⊢ <;> grind

lemma batch_sum (s : G.Record) (j : ℕ) (f : G.Record → ℝ) (hx : x ∉ A) :
    ∑ t ∈ G.batch s j (insert x A), f t =
    ∑ u ∈ G.batch s j {x}, ∑ t ∈ G.batch u j A, f t := by
  rw [G.batch_insert hx]
  apply Finset.sum_biUnion
  intro u hu v hv hne
  refine Finset.disjoint_left.mpr fun t ht ht' => ?_
  exact hne (G.assign_unique ((G.batch_iff _ _ _ _).mp hu) ((G.batch_iff _ _ _ _).mp hv)
    (G.keeps ((G.batch_iff _ _ _ _).mp ht)) (G.keeps ((G.batch_iff _ _ _ _).mp ht')))

lemma batch_le (f : G.Record → ℝ)
    (h : ∀ s : G.Record, ∀ j ≤ G.k, ∀ x ∈ G.centers j, G.tag s j x = .none →
      ∑ t ∈ G.batch s j {x}, f t ≤ f s)
    (hv : G.vacantBatch s j A) : ∑ t ∈ G.batch s j A, f t ≤ f s := by
  induction A using Finset.induction_on generalizing s with
  | empty => rw [G.batch_empty,Finset.sum_singleton]
  | @insert x A hx ih =>
    obtain ⟨hj,hA,hv⟩ := hv
    have hxx := Finset.mem_insert_self x A
    rw [G.batch_sum s j f hx]
    refine (Finset.sum_le_sum fun u hu => ?_).trans (h s j hj x (hA hxx) (hv x hxx))
    refine ih ⟨hj,(Finset.subset_insert x A).trans hA,?_⟩
    intro y hy
    have hne : y ≠ x := fun he => hx (he ▸ hy)
    have htag := (G.batch_iff _ _ _ _).mp hu ⟨j,by omega⟩ y
    simp only [Finset.mem_singleton,hne,and_false,ite_false] at htag
    rw [tag,dite_eq_left hj,htag]
    simpa only [tag,dite_eq_left hj] using hv y (Finset.mem_insert_of_mem hy)

theorem read_sum (f : G.Record → ℝ)
    (h : ∀ s : G.Record, ∀ j ≤ G.k, ∀ x ∈ G.centers j, G.tag s j x = .none →
      ∑ t ∈ G.batch s j {x}, f t ≤ f s) :
    ∑ t ∈ G.leaves, f t ≤ f (fun _ _ => .none) :=
  G.tree_sum f fun _ _ _ hv => G.batch_le f h hv

end ExactHubbard.Layout
