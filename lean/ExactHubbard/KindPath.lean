-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MixedCriterion
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {x y : V d L} {r : ℕ}

lemma neighbor_kind (hx : x ∈ G.centers 0) (hy : y ∈ G.centers 0)
    (hn : x ∉ G.contour s) (hm : y ∉ G.contour s)
    (hd : torusMaxDist x y ≤ G.q) : G.kind s x = G.kind s y := by
  have ha : G.kind s x ≠ .low := fun h => hn (Finset.mem_filter.mpr ⟨hx,Or.inl h⟩)
  have hb : G.kind s y ≠ .low := fun h => hm (Finset.mem_filter.mpr ⟨hy,Or.inl h⟩)
  rcases G.kind_mem s x with h|h|h <;> rcases G.kind_mem s y with g|g|g <;>
    try contradiction
  · rw [h,g]
  · exact False.elim (hn (Finset.mem_filter.mpr ⟨hx,Or.inr ⟨y,hy,hd,Or.inl ⟨h,g⟩⟩⟩))
  · exact False.elim (hn (Finset.mem_filter.mpr ⟨hx,Or.inr ⟨y,hy,hd,Or.inr ⟨h,g⟩⟩⟩))
  · rw [h,g]

theorem same_kind_away (hx : x ∈ G.centers 0) (hy : y ∈ G.centers 0)
    (hn : x ∉ G.collar s r) (hd : torusMaxDist y x ≤ r * G.q) :
    G.kind s y = G.kind s x := by
  induction r generalizing y with
  | zero =>
    rw [zero_mul,Nat.le_zero,Whitney.torusMaxDist_eq_zero] at hd
    rw [hd]
  | succ r ih =>
    have hn' : x ∉ G.collar s r := by
      intro h
      obtain ⟨_,z,hz,h⟩ := Finset.mem_filter.mp h
      exact hn (Finset.mem_filter.mpr ⟨hx,z,hz,h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩)
    have hxc := hx
    rw [G.centers_zero] at hxc hy
    obtain ⟨v,hv,hv'⟩ := near_offset (r := r+1) G.grid.positive G.grid.divides hy hxc hd
    let u := fun i => max (-(r:ℤ)) (min (r:ℤ) (v i))
    have hu (i) : -(r:ℤ) ≤ u i ∧ u i ≤ r := by unfold u; omega
    have hw (i) : -((1:ℕ):ℤ) ≤ (v-u) i ∧ (v-u) i ≤ ((1:ℕ):ℤ) := by
      have := hv i
      simp only [Pi.sub_apply,u]; omega
    let z := stepBy G.q x u
    have hzc : z ∈ G.centers 0 := by
      rw [G.centers_zero]; exact step_corner G.grid.divides hxc u
    have hzx : torusMaxDist z x ≤ r * G.q := step_distance x hu
    have hyz : torusMaxDist y z ≤ G.q := by
      have he : y = stepBy G.q z (v-u) := by
        unfold z; rw [← stepBy_add,add_sub_cancel,hv']
      rw [he]; simpa [near] using step_distance (q := G.q) z hw
    refine (G.neighbor_kind (by rwa [G.centers_zero]) hzc ?_ ?_ hyz).trans (ih hzc hn' hzx)
    · exact fun h => hn (Finset.mem_filter.mpr ⟨hx,y,h,by rwa [torusMaxDist_comm]⟩)
    · exact fun h => hn' (Finset.mem_filter.mpr ⟨hx,z,h,by rwa [torusMaxDist_comm]⟩)

end ExactHubbard.Layout
