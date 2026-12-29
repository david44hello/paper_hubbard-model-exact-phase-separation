-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SolidLeaf
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {x : V d L}

lemma quiet_three (hs : s ∈ G.leaves) : ∀ i a, ¬ G.rule3 s i a := by
  intro i a ha
  let p := fun k => ∃ j y, G.rule3 s j y ∧ G.k-j = k
  have hp : ∃ k, p k := ⟨_,i,a,ha,rfl⟩
  obtain ⟨j,y,hj,he⟩ := Nat.find_spec hp
  let r := fun n => ∃ z, G.rule3 s j z ∧ G.order (j,z) = n
  have hr : ∃ n, r n := ⟨_,y,hj,rfl⟩
  obtain ⟨z,hz,hord⟩ := Nat.find_spec hr
  apply (Finset.mem_filter.mp hs).2.2 j z
  refine Or.inr ⟨G.quiet hs,hz,?_⟩
  intro k u hu
  have hk : G.k-j ≤ G.k-k := he.le.trans (Nat.find_min' hp ⟨k,u,hu,rfl⟩)
  have hk' : k ≤ G.k := hu.1.1
  rcases lt_or_eq_of_le (by omega : k ≤ j) with h|rfl
  · exact Or.inl h
  · exact Or.inr ⟨rfl,hord.le.trans (Nat.find_min' hr ⟨u,hu,rfl⟩)⟩

lemma tip_away (hs : s ∈ G.leaves) {i : ℕ} {a : V d L}
    (ha : G.active s i a) : Disjoint (G.baseSet i a) (G.collar s G.M) := by
  have hd : G.deep s i a := by
    by_contra hn
    exact G.quiet hs i a ⟨ha,hn⟩
  exact Classical.byContradiction fun h => G.quiet_three hs i a ⟨ha,hd,h⟩

theorem read_collar (hs : s ∈ G.leaves) (hx : x ∈ G.collar s G.M) :
    G.tag s 0 x ≠ .none ∧ G.kind s x = markKind (G.tag s 0 x) := by
  have h₀ : x ∈ G.centers 0 := (Finset.mem_filter.mp hx).1
  have hr := G.leaf_reached hs
  obtain ⟨i,hi,a,ha,hx',hp,hn⟩ := G.find_tip hr h₀
  have hz : i = 0 := by
    by_contra h
    have hact : G.active s i a := ⟨hi,Nat.pos_of_ne_zero h,ha,hp,hn⟩
    exact Finset.disjoint_left.mp (G.tip_away hs hact) hx' hx
  subst i
  have he : x = a := by rw [G.base_eq ha] at hx'; exact Finset.mem_singleton.mp hx'
  subst a
  exact ⟨hp,G.inherited_kind hr hi ha hx' hp hn⟩

end ExactHubbard.Layout
