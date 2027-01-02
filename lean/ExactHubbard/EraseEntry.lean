-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BranchOrder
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L]

def restored (D : SetOfSites d L) (X : Occupation d L) :=
  X ∪ D.image (fun x => (x,(1:Fin 2)))

def removalSign : List (V d L) → Occupation d L → ℂ
  | [], _ => 1
  | x::l, X => if (x,1) ∈ X then 0 else (jwSign (x,(1:Fin 2)) X:ℂ) *
      removalSign l (insert (x,1) X)

lemma remove_entry (l : List (V d L)) (ψ : Vec d L) (X : Occupation d L) :
    removeList (d := d) l ψ X =
      removalSign (d := d) l X * ψ (restored (d := d) l.toFinset X) := by
  induction l generalizing X with
  | nil => simp [removeList,removalSign,restored]
  | cons x l ih =>
    have hh : removeList (d := d) (x::l) = annihilate (x,1) * removeList (d := d) l :=
      by simp [removeList]
    have he : restored (d := d) (x::l).toFinset X =
        restored (d := d) l.toFinset (insert (x,1) X) := by
      simp [restored]
    rw [hh,Module.End.mul_apply,annihilate_apply,removalSign,he,ih]
    split <;> simp [mul_assoc]

def entryFactor (A D : SetOfSites d L) (X : Occupation d L) :=
  if A ∩ FixedU.doublons (d := d) (restored (d := d) D X) = D then
    removalSign (d := d) D.toList X else 0

lemma erase_entry (A D : SetOfSites d L) (X : Occupation d L) (ψ : Vec d L) :
    erase (d := d) A D ψ X =
      entryFactor (d := d) A D X * ψ (restored (d := d) D X) := by
  rw [erase,remove_entry,Finset.toList_toFinset,subset_entry,entryFactor]
  split <;> simp

lemma restored_holes (A D : SetOfSites d L) (X : Occupation d L)
    (h : entryFactor (d := d) A D X ≠ 0) :
    holesAt (d := d) A (restored (d := d) D X) = holesAt (d := d) A X := by
  have hd : A ∩ FixedU.doublons (d := d) (restored (d := d) D X) = D := by
    by_contra hn
    simp [entryFactor,hn] at h
  unfold holesAt
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  by_cases hx : x ∈ D
  · have hh := (Finset.mem_inter.mp (hd.symm ▸ hx :
        x ∈ A ∩ FixedU.doublons (d := d) (restored (d := d) D X))).2
    have h₀ : (x,(0:Fin 2)) ∈ X := by
      have h₁ : (x,0) ∈ restored (d := d) D X := (Finset.mem_filter.mp hh).2.1
      simpa [restored] using h₁
    simp [restored,h₀]
  simp [restored,hx]

end ExactHubbard.Coherent
