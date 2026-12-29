-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MassEquality
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- A batch changes precisely the entries of a whole sibling group. -/
def batch (s : G.Record) (j : ℕ) (A : SetOfSites d L) :=
  Finset.univ.filter (fun t => G.assign s t j A)

def belowLeaves (s : G.Record) :=
  G.leaves.filter (Relation.ReflTransGen G.advance s)

variable {s t : G.Record} {i : ℕ} {a : V d L}

lemma batch_iff (s t : G.Record) (j : ℕ) (A : SetOfSites d L) :
    t ∈ G.batch s j A ↔ G.assign s t j A := by simp [batch]

lemma next_batch (h : G.next s i a) :
    G.advance s t ↔ t ∈ G.batch s (i-1) (G.children i a) := by
  rw [batch_iff]
  constructor
  · rintro ⟨j,y,hj,ha⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (G.next_unique h hj)
    exact ha
  · exact fun ha => ⟨i,a,h,ha⟩

lemma child_self (_hi : i ≤ G.k) (ha : a ∈ G.centers i) : a ∈ G.children i a := by
  have hp := Nat.mul_pos (G.positive i) G.grid.positive
  refine Finset.mem_inter.mpr ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun j => by simpa only [sideAt,sub_self,ZMod.val_zero] using hp⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun c =>
    (G.level_dvd (Nat.sub_le i 1)).trans ((Finset.mem_filter.mp ha).2 c)⟩

lemma next_size (h : G.advance s t) : (G.readSet s).card < (G.readSet t).card := by
  obtain ⟨i,a,hn,ha⟩ := h
  have hk := G.keeps ha
  obtain ⟨hi,_,hc,_,_⟩ := G.event hn
  refine Finset.card_lt_card ⟨?_,?_⟩
  · rintro ⟨j,y⟩ hy
    have he : s j y ≠ .none := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change t j y ≠ .none
    rwa [← hk j y he]
  · intro hsub
    let j : Fin (G.k+1) := ⟨i-1,by omega⟩
    have he := ha j a
    have hm := G.child_self hi hc
    unfold children at hm
    rw [ite_eq_left (show j.val = i-1 ∧ a ∈ _ from ⟨rfl,hm⟩)] at he
    have ht : (j,a) ∈ G.readSet t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,admissible_present he.2⟩
    exact (Finset.mem_filter.mp (hsub ht)).2 he.1

lemma branches_sum (h : G.next s i a) (f : G.Record → ℝ) :
    ∑ r ∈ G.belowLeaves s, f r =
      ∑ t ∈ G.batch s (i-1) (G.children i a), ∑ r ∈ G.belowLeaves t, f r := by
  let A := G.batch s (i-1) (G.children i a)
  have hd : (A : Set G.Record).PairwiseDisjoint G.belowLeaves := by
    intro u hu v hv hne
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    exact hne (G.advance_unique ((G.next_batch h).mpr hu) ((G.next_batch h).mpr hv)
      (G.kept (Finset.mem_filter.mp hr).2) (G.kept (Finset.mem_filter.mp hr').2))
  have he : G.belowLeaves s = A.biUnion G.belowLeaves := by
    ext r
    rw [belowLeaves,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨hl,hr⟩
      rcases G.first_advance hr with rfl|⟨u,hu,hur⟩
      · exact ((Finset.mem_filter.mp hl).2.2 i a h).elim
      exact ⟨u,(G.next_batch h).mp hu,Finset.mem_filter.mpr ⟨hl,hur⟩⟩
    · rintro ⟨u,hu,hur⟩
      obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hur
      exact ⟨hl,Relation.ReflTransGen.head ((G.next_batch h).mpr hu) hr⟩
  rw [he,Finset.sum_biUnion hd]

lemma start_sum (f : G.Record → ℝ) :
    ∑ r ∈ G.leaves, f r =
      ∑ t ∈ G.batch (fun _ _ => .none) G.k (G.centers G.k), ∑ r ∈ G.belowLeaves t, f r := by
  let A := G.batch (fun _ _ => .none) G.k (G.centers G.k)
  have hd : (A : Set G.Record).PairwiseDisjoint G.belowLeaves := by
    intro u hu v hv hne
    refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    exact hne (G.assign_unique ((G.batch_iff _ _ _ _).mp hu) ((G.batch_iff _ _ _ _).mp hv)
      (G.kept (Finset.mem_filter.mp hr).2) (G.kept (Finset.mem_filter.mp hr').2))
  have he : G.leaves = A.biUnion G.belowLeaves := by
    ext r; rw [Finset.mem_biUnion]
    constructor
    · intro hl
      obtain ⟨u,hu,hr⟩ := G.leaf_reached hl
      exact ⟨u,(G.batch_iff _ _ _ _).mpr hu,Finset.mem_filter.mpr ⟨hl,hr⟩⟩
    · rintro ⟨_,_,hr⟩; exact (Finset.mem_filter.mp hr).1
  rw [he,Finset.sum_biUnion hd]

end ExactHubbard.Layout
