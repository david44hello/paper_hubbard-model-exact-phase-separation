-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import WeakExchange.GridBuild
public import WeakExchange.CellBudgetCells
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

def innerCube (d : Dim) (L q Q : ℕ) [NeZero L] : SetOfSites d L :=
  cube (Q-2*q) (fun _ => (q : ZMod L))

def outerCube (d : Dim) (L q Q : ℕ) [NeZero L] : SetOfSites d L :=
  cube (Q+2*q) (fun _ => -(q : ZMod L))

def layer (d : Dim) (L q Q : ℕ) [NeZero L] :=
  outerCube d L q Q \ innerCube d L q Q

lemma inside (hs : 2*q ≤ Q) (hL : 4*Q ≤ L) {x : V d L}
    (h : x ∈ innerCube d L q Q) (i : Fin d.toNat) :
    q ≤ (x i).val ∧ (x i).val < Q-q := by
  have h₁ := (Finset.mem_filter.mp h).2 i
  have h₂ : (x i - q).val < Q - 2*q := h₁
  have he : (x i).val = (x i - q).val + q := by
    have hc : (q : ZMod L).val = q := ZMod.val_natCast_of_lt (by omega)
    have hlt : (x i - q).val + (q : ZMod L).val < L := by rw [hc]; omega
    have heq := ZMod.val_add_of_lt hlt
    rwa [sub_add_cancel,hc] at heq
  omega

lemma outside (hq : 0 < q) (hs : 2*q ≤ Q) (hL : 4*Q ≤ L) {x : V d L}
    (h : x ∉ outerCube d L q Q) :
    ∃ i, Q+q ≤ (x i).val ∧ (x i).val < L-q := by
  simp only [outerCube,cube,Finset.mem_filter,Finset.mem_univ,true_and,sub_neg_eq_add] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  have hx := (x i).val_lt
  have hc : (q : ZMod L).val = q := ZMod.val_natCast_of_lt (by omega)
  by_cases h' : (x i).val + (q : ZMod L).val < L
  · rw [ZMod.val_add_of_lt h',hc] at hi
    omega
  · rw [ZMod.val_add_of_le (not_lt.mp h'),hc] at hi
    omega

lemma nested (hq : 0 < q) (hs : 2*q ≤ Q) (hL : 4*Q ≤ L) :
    innerCube d L q Q ⊆ outerCube d L q Q := by
  intro x hx
  by_contra ho
  obtain ⟨i,hi⟩ := outside hq hs hL ho
  have := inside hs hL hx i
  omega

lemma size (d : Dim) (hq : 0 < q) (hs : 2*q ≤ Q) (hL : 4*Q ≤ L) :
    ((layer d L q Q).card:ℝ) ≤ 16 * q * (Q:ℝ)^(d.toNat-1) := by
  rw [layer,Finset.card_sdiff_of_subset (nested hq hs hL),
    Nat.cast_sub (Finset.card_le_card (nested hq hs hL))]
  rw [outerCube,innerCube,cube_card _ (by omega),cube_card _ (by omega),
    Nat.cast_pow,Nat.cast_pow,Nat.cast_sub hs]
  push_cast
  have hh : (2:ℝ)*q ≤ Q := by exact_mod_cast hs
  have hsq := pow_le_pow_left₀ (by positivity) hh 2
  cases d <;> norm_num [Dim.toNat]
  · nlinarith
  · linarith only [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) q)]

end Faces

end ExactHubbard.Space
