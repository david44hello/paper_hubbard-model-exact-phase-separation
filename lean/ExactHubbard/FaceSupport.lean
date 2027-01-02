-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FaceLayer
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

namespace Faces
variable {L q Q : ℕ} [NeZero L]

omit [NeZero L] in
lemma same_or_step {x y z : V d L} (h : y = x ∨ (torusGraph d.toNat L).Adj x y)
    (i : Fin d.toNat) :
    (y-z) i = (x-z) i ∨ (y-z) i = (x-z) i + 1 ∨ (x-z) i = (y-z) i + 1 := by
  rcases h with rfl | ⟨_,j,h|h⟩
  · exact Or.inl rfl
  · by_cases he : i = j
    · subst i; right; left; simp [h]; abel
    · left; simp [h,Pi.single_eq_of_ne he]
  · by_cases he : i = j
    · subst i; right; right; simp [h]; abel
    · left; simp [h,Pi.single_eq_of_ne he]

lemma close_val (hl : 1 < L) {u v : ZMod L}
    (he : v = u ∨ v = u+1 ∨ u = v+1) (hu : 1 ≤ u.val ∧ u.val+1 < L) :
    v.val ≤ u.val+1 ∧ u.val ≤ v.val+1 := by
  have h1 : (1 : ZMod L).val = 1 := by rw [← Nat.cast_one,ZMod.val_natCast_of_lt hl]
  rcases he with rfl|rfl|he
  · omega
  · rw [ZMod.val_add_of_lt (by omega),h1]
    omega
  · have hv := v.val_lt
    have hval := congrArg ZMod.val he
    by_cases ha : v.val + (1:ZMod L).val < L
    · rw [ZMod.val_add_of_lt ha] at hval; omega
    · rw [ZMod.val_add_of_le (not_lt.mp ha)] at hval; omega

/-- The same conclusion holds at the site and each of its nearest
neighbors, because the layer is wider than the transition ramp. -/
lemma off_layer (hq : 0 < q) (hs : 2*q ≤ Q) (hL : 4*Q ≤ L)
    {x z : V d L} (hx : x-z ∉ layer d L q Q)
    {y : V d L} (hy : y = x ∨ (torusGraph d.toNat L).Adj x y) :
    blockCutoff d L q Q z y = if x ∈ cube Q z then (1:ℝ) else 0 := by
  have hlt : ¬ L ≤ Q := by omega
  by_cases hi : x-z ∈ innerCube d L q Q
  · have hmem : x ∈ cube Q z := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
      exact lt_of_lt_of_le (inside hs hL hi i).2 (Nat.sub_le _ _)
    rw [ite_eq_left hmem,blockCutoff]
    refine Finset.prod_eq_one fun i _ => ?_
    have hxi := inside hs hL hi i
    have hclose := close_val (by omega) (same_or_step (z := z) hy i) (by omega)
    have heq : rampIndex L Q (q/4) ((y-z) i) = 2*(q/4)+1 := by
      unfold rampIndex
      dsimp only
      split_ifs <;> omega
    change blockCutoff1D L q Q (z i) (y i) = 1
    rw [blockCutoff1D,ite_eq_right hlt,← Pi.sub_apply,heq,trigRamp_top]
  · have ho : x-z ∉ outerCube d L q Q :=
      fun h => hx (Finset.mem_sdiff.mpr ⟨h,hi⟩)
    obtain ⟨i,hxi⟩ := outside hq hs hL ho
    have hmem : x ∉ cube Q z := by
      intro h
      have hm : ((x-z) i).val < Q := (Finset.mem_filter.mp h).2 i
      omega
    rw [ite_eq_right hmem,blockCutoff]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hclose := close_val (by omega) (same_or_step (z := z) hy i) (by omega)
    have heq : rampIndex L Q (q/4) ((y-z) i) = 0 := by
      unfold rampIndex
      dsimp only
      split_ifs <;> omega
    change blockCutoff1D L q Q (z i) (y i) = 0
    rw [blockCutoff1D,ite_eq_right hlt,← Pi.sub_apply,heq,trigRamp_zero]

end Faces

end ExactHubbard.Space
