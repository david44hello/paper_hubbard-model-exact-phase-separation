-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EraseRaw
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

variable {d : Dim} {L : ℕ} [NeZero L] {α ι : Type} [Fintype α]
    {A D : SetOfSites d L} {X : Occupation d L}

lemma down_absent (l : List (V d L)) (X : Occupation d L)
    (h : removalSign (d := d) l X ≠ 0) (x : V d L) (hx : x ∈ l) : (x,1) ∉ X := by
  induction l generalizing X with
  | nil => contradiction
  | cons y l ih =>
    rw [removalSign] at h
    split at h
    · contradiction
    rename_i hy
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hy
    exact fun hx' => ih _ (right_ne_zero_of_mul h) hx (Finset.mem_insert_of_mem hx')

lemma no_inner_pair (h : entryFactor (d := d) A D X ≠ 0) :
    A ∩ FixedU.doublons (d := d) X = ∅ := by
  unfold entryFactor at h
  split at h
  · rename_i he
    refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨ha,hd⟩ := Finset.mem_inter.mp hx
    obtain ⟨h₀,h₁⟩ := (Finset.mem_filter.mp hd).2
    have hc : x ∈ D := by
      rw [← he]
      exact Finset.mem_inter.mpr ⟨ha,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_union_left _ h₀,Finset.mem_union_left _ h₁⟩⟩
    exact down_absent D.toList X h x (Finset.mem_toList.mpr hc) h₁
  contradiction

lemma shift_signed (h : entryFactor (d := d) A D X ≠ 0) :
    signed (d := d) A (restored (d := d) D X) =
      (holesAt (d := d) A X:ℤ) - D.card := by
  have hd : A ∩ FixedU.doublons (d := d) (restored (d := d) D X) = D := by
    by_contra hn; simp [entryFactor,hn] at h
  rw [signed,pairsAt,hd,restored_holes A D X h]

lemma cut_sector (A D : SetOfSites d L) (u : ι → Occupation d L → Fock α)
    (i : ι × ↥(charges (d := d) A α)) (X : Occupation d L) (Y : Finset α) :
    cutRow A D (split (d := d) A u i) X Y =
      if (Y.card:ℤ) + holesAt (d := d) A X = i.2.val + D.card then
        cutRow A D (u i.1) X Y else 0 := by
  by_cases h : entryFactor (d := d) A D X = 0
  · simp [cutRow,h]
  simp only [cutRow,split,PiLp.smul_apply,smul_eq_mul,shift_signed h]
  split_ifs with h₁ h₂ h₃
  · rfl
  · omega
  · omega
  rw [mul_zero]

end ExactHubbard.Coherent
