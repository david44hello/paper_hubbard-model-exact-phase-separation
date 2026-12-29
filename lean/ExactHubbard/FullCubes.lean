-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Nesting
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open scoped Classical
variable {α : Type} [DecidableEq α]

/-- The maximal members of a finite nested-or-disjoint family cover its
union without overlaps. -/
theorem maximal_cover (F : Finset (Finset α))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ x ∈ A, x ∈ B → A ⊆ B ∨ B ⊆ A) :
    ∃ H ⊆ F, (H : Set (Finset α)).PairwiseDisjoint id ∧ H.biUnion id = F.biUnion id := by
  let H := F.filter fun A => ∀ B ∈ F, A ⊆ B → B = A
  have hsub : H ⊆ F := Finset.filter_subset _ _
  refine ⟨H,hsub,?_,Finset.Subset.antisymm (Finset.biUnion_subset_biUnion_of_subset_left id hsub) ?_⟩
  · intro A ha B hb hne
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rcases h A (hsub ha) B (hsub hb) x hx hy with hab|hba
    · exact hne ((Finset.mem_filter.mp ha).2 B (hsub hb) hab).symm
    · exact hne ((Finset.mem_filter.mp hb).2 A (hsub ha) hba)
  · intro x hx
    obtain ⟨A,ha,hx⟩ := Finset.mem_biUnion.mp hx
    let G := F.filter (A ⊆ ·)
    obtain ⟨B,hb,hm⟩ := Finset.exists_max_image G Finset.card
      ⟨A,Finset.mem_filter.mpr ⟨ha,Finset.Subset.refl _⟩⟩
    obtain ⟨hf,hab⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_biUnion.mpr ⟨B,Finset.mem_filter.mpr ⟨hf,?_⟩,hab hx⟩
    intro C hc hbc
    exact (Finset.eq_of_subset_of_card_le hbc
      (hm C (Finset.mem_filter.mpr ⟨hc,hab.trans hbc⟩))).symm

namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

def fullFamily (s : G.Record) : Finset (SetOfSites d L) :=
  (Finset.range (G.k+1)).biUnion fun i =>
    ((G.centers i).filter fun a => ¬G.expanded s i a ∧ G.tag s i a = .full).image
      (G.baseSet i)

def fullSet (s : G.Record) := (G.centers 0).filter fun x => G.kind s x = .full

lemma member_full (s : G.Record) (A : SetOfSites d L) :
    A ∈ G.fullFamily s ↔ ∃ i ≤ G.k, ∃ a ∈ G.centers i,
      ¬ G.expanded s i a ∧ G.tag s i a = .full ∧ G.baseSet i a = A := by
  simp [fullFamily,Finset.mem_biUnion,Finset.mem_image, and_assoc]

lemma full_union (s : G.Record) : (G.fullFamily s).biUnion id = G.fullSet s := by
  ext x
  rw [Finset.mem_biUnion,fullSet,Finset.mem_filter]
  constructor
  · rintro ⟨A,hA,hx⟩
    obtain ⟨i,hi,a,ha,hn,hf,rfl⟩ := (G.member_full s A).mp hA
    have hh : G.inherits s x .full := ⟨i,hi,a,ha,hx,hn,hf⟩
    exact ⟨G.included hi ha hx,by simp [kind,hh]⟩
  · rintro ⟨_,hh⟩
    have hf : G.inherits s x .full := by
      by_contra hn
      unfold kind at hh
      rw [ite_eq_right hn] at hh
      split at hh <;> contradiction
    obtain ⟨i,hi,a,ha,hx,hn,h⟩ := hf
    exact ⟨_,(G.member_full s _).mpr ⟨i,hi,a,ha,hn,h,rfl⟩,hx⟩

lemma full_cover (s : G.Record) :
    ∃ H ⊆ G.fullFamily s, (H : Set (SetOfSites d L)).PairwiseDisjoint id ∧
      H.biUnion id = G.fullSet s := by
  rw [← G.full_union]
  apply maximal_cover
  intro A hA B hB x hx hy
  obtain ⟨i,hi,a,ha,_,_,rfl⟩ := (G.member_full s A).mp hA
  obtain ⟨j,hj,b,hb,_,_,rfl⟩ := (G.member_full s B).mp hB
  rcases le_total i j with h|h
  · exact Or.inl (G.nested_of_meet h hj ha hb hx hy)
  · exact Or.inr (G.nested_of_meet h hi hb ha hy hx)

end Layout

end ExactHubbard
