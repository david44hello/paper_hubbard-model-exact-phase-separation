-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Potential
public import HubbardCoexistence.Phys.Bridge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open HubbardCoexistence

open Finset HubbardCoexistence.Phys
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def twoStep (x : V) : Finset V :=
  insert x (G.neighborFinset x ∪ (G.neighborFinset x).biUnion (fun y => G.neighborFinset y))

theorem two_step_card {D : ℕ} (hD : ∀ x, (G.neighborFinset x).card ≤ D) (x : V) :
    (twoStep G x).card ≤ 1 + D + D * D := by
  have hu : ((G.neighborFinset x).biUnion (fun y => G.neighborFinset y)).card ≤ D * D := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _y ∈ G.neighborFinset x, D := sum_le_sum fun y _ => hD y
      _ ≤ D * D := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (hD x)
  unfold twoStep
  exact (card_insert_le _ _).trans ((Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add (hD x) hu)) 1).trans (by omega))

theorem connected_small {S : Finset V} (hs : S.card ≤ 3)
    (hc : (G.induce (S : Set V)).Connected) {x : V} (hx : x ∈ S) :
    S ⊆ twoStep G x := by
  intro y hy
  rw [twoStep,mem_insert,mem_union]
  by_cases hxy : y = x
  · exact Or.inl hxy
  by_cases ha : G.Adj x y
  · exact Or.inr (Or.inl ((G.mem_neighborFinset _ _).mpr ha))
  let X : ↥(S : Set V) := ⟨x,hx⟩
  let Y : ↥(S : Set V) := ⟨y,hy⟩
  have : Nontrivial ↥(S : Set V) := ⟨⟨Y,X,fun h => hxy (congrArg Subtype.val h)⟩⟩
  obtain ⟨z,hz⟩ := hc.preconnected.exists_adj_of_nontrivial X
  obtain ⟨w,hw⟩ := hc.preconnected.exists_adj_of_nontrivial Y
  change G.Adj x z.val at hz
  change G.Adj y w.val at hw
  have hzx := hz.ne.symm
  have hwy := hw.ne.symm
  have hzy : z.val ≠ y := fun h => ha (h ▸ hz)
  have hwx : w.val ≠ x := fun h => ha (h ▸ hw.symm)
  have hzw : z.val = w.val := by
    by_contra h
    have hsub : ({z.val,w.val,y,x} : Finset V) ⊆ S := by
      simp [insert_subset_iff,hx,hy]
    have h4 : ({z.val,w.val,y,x} : Finset V).card = 4 := by
      simp [h,hzx,hzy,hwy,hwx,hxy]
    exact (by omega : ¬4 ≤ S.card) (h4 ▸ card_le_card hsub)
  exact Or.inr (Or.inr (mem_biUnion.mpr
    ⟨z.val,(G.mem_neighborFinset _ _).mpr hz,(G.mem_neighborFinset _ _).mpr (hzw.symm ▸ hw.symm)⟩))

lemma torus_degree_cap (d : Dim) (L : ℕ) [NeZero L] (x : FixedU.V d L) :
    ((torusGraph d.toNat L).neighborFinset x).card ≤ 2 * d.toNat := by
  have he : (torusGraph d.toNat L).neighborFinset x =
      univ.filter (fun y => (torusGraph d.toNat L).Adj x y) := by ext; simp
  rw [he]
  exact torus_degLe d.toNat L x

end FixedU
