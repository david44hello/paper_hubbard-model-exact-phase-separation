-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LocalTerms
public import FixedU.HBounds
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]
variable {x y : V d L}

theorem pinch_entry (S : SetOfSites d L) (A : Op d L) (ψ : Vec d L) (X : Occupation d L) :
    pinchDoublons S A ψ X =
      A (localDoublonProj (d := d) S (S ∩ doublons (d := d) X).card ψ) X := by
  rw [pinchDoublons, end_sum_apply, Finset.sum_eq_single (S ∩ doublons (d := d) X).card]
  · simp [Module.End.mul_apply,localDoublonProj_apply]
  · intro k _ hk
    simp [Module.End.mul_apply,localDoublonProj_apply,Ne.symm hk]
  · intro hm
    exact (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
      Finset.inter_subset_left)))).elim

lemma two_counts (X : Occupation d L) (h : x ≠ y) :
    (({x,y} : SetOfSites d L) ∩ doublons (d := d) X).card =
      (if (x,0) ∈ X ∧ (x,1) ∈ X then 1 else 0) +
      (if (y,0) ∈ X ∧ (y,1) ∈ X then 1 else 0) := by
  rw [show ({x,y} : SetOfSites d L) ∩ doublons (d := d) X =
      ({x,y} : SetOfSites d L).filter (· ∈ doublons (d := d) X) by ext; simp]
  have hs : ({y} : SetOfSites d L).filter (· ∈ FixedU.doublons (d := d) X) =
      if (y,0) ∈ X ∧ (y,1) ∈ X then {y} else ∅ := by
    ext a
    split <;> simp [FixedU.doublons] <;> grind
  rw [Finset.filter_insert, hs]
  by_cases hx : (x,0) ∈ X ∧ (x,1) ∈ X <;>
    by_cases hy : (y,0) ∈ X ∧ (y,1) ∈ X <;>
    simp [h,FixedU.doublons,hx,hy]

omit [NeZero L] in
lemma exchange_mem (X : Occupation d L) (x y a : V d L) (σ : Fin 2) :
    (a,σ) ∈ exchanged (d := d) X x y ↔ (Equiv.swap x y a, σ) ∈ X := by
  rw [exchanged,Finset.mem_map]
  constructor
  · rintro ⟨⟨b,τ⟩,hb,he⟩
    change (Equiv.swap x y b,τ) = (a,σ) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simpa using hb
  · intro h
    refine ⟨_,h,?_⟩
    change (Equiv.swap x y (Equiv.swap x y a),σ) = _
    simp

omit [NeZero L] in
lemma exchange_symm (X : Occupation d L) (x y : V d L) :
    exchanged (d := d) X y x = exchanged (d := d) X x y := by
  rw [exchanged,exchanged,Equiv.swap_comm y x]

omit [NeZero L] in
lemma exchange_twice (X : Occupation d L) (x y : V d L) :
    exchanged (d := d) (exchanged (d := d) X x y) x y = X := by
  ext ⟨a,σ⟩
  rw [exchange_mem,exchange_mem,Equiv.swap_apply_self]

omit [NeZero L] in
lemma move_eq_exchange (X : Occupation d L) (h : x ≠ y) (σ : Fin 2)
    (hx : (x,σ) ∈ X) (hy : (y,σ) ∉ X)
    (hother : (x,1-σ) ∈ X ↔ (y,1-σ) ∈ X) :
    hopTo (y,σ) (x,σ) X = exchanged (d := d) X x y := by
  ext ⟨z,τ⟩
  rw [exchange_mem]
  have hdiff : 1 - σ ≠ σ := by fin_cases σ <;> decide
  have hsplit : τ = σ ∨ τ = 1-σ := by fin_cases σ <;> fin_cases τ <;> decide
  by_cases ha : z = x
  · subst z
    rcases hsplit with rfl|rfl <;> simp [hopTo,h,hx,hy,hdiff,hother]
  by_cases hb : z = y
  · subst z
    rcases hsplit with rfl|rfl <;> simp [hopTo,h.symm,hx,hy,hdiff,hother]
  simp [hopTo,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

lemma local_move_count (X : Occupation d L) (h : x ≠ y) (σ : Fin 2)
    (hx : (x,σ) ∈ X) (hy : (y,σ) ∉ X) :
    (({x,y} : SetOfSites d L) ∩ doublons (d := d) (hopTo (y,σ) (x,σ) X)).card =
      (({x,y} : SetOfSites d L) ∩ doublons (d := d) X).card ↔
      ((x,1-σ) ∈ X ↔ (y,1-σ) ∈ X) := by
  rw [two_counts _ h,two_counts _ h]
  fin_cases σ
  · change (x,0) ∈ X at hx
    change (y,0) ∉ X at hy
    by_cases ha : (x,1) ∈ X <;> by_cases hb : (y,1) ∈ X <;>
      norm_num [hopTo,h,h.symm,hx,hy,ha,hb]
  · change (x,1) ∈ X at hx
    change (y,1) ∉ X at hy
    by_cases ha : (x,0) ∈ X <;> by_cases hb : (y,0) ∈ X <;>
      norm_num [hopTo,h,h.symm,hx,hy,ha,hb]

def coeff (X : Occupation d L) (x y : V d L) (σ : Fin 2) : ℂ :=
  if (x,σ) ∈ X ∧ (y,σ) ∉ X ∧ ((x,1-σ) ∈ X ↔ (y,1-σ) ∈ X)
  then (hopAmp (stdSign _) (y,σ) (x,σ) X : ℂ) else 0

lemma one_move (X : Occupation d L) (h : x ≠ y) (σ : Fin 2) (ψ : Vec d L) :
    (create (x,σ) * annihilate (y,σ))
      (localDoublonProj (d := d) {x,y} (({x,y} : SetOfSites d L) ∩ doublons (d := d) X).card ψ) X =
      coeff (d := d) X x y σ * ψ (exchanged (d := d) X x y) := by
  rw [create_annihilate_apply (by simp [h] : (x,σ) ≠ (y,σ)),coeff,localDoublonProj_apply]
  by_cases hx : (x,σ) ∈ X
  · by_cases hy : (y,σ) ∉ X
    · simp only [local_move_count X h σ hx hy]
      by_cases hh : (x,1-σ) ∈ X ↔ (y,1-σ) ∈ X
      · simp [hx,hy,hh,move_eq_exchange X h σ hx hy hh]
      · simp [hx,hy,hh]
    · simp [hy]
  · simp [hx]

end ExactHubbard
