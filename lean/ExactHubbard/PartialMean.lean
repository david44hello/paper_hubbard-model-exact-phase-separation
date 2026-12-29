-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PartialErase
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {A S : SetOfSites d L} {x : V d L}

def mean (A : SetOfSites d L) (ψ : Vec d L) (W : Op d L) :=
  ∑ D ∈ A.powerset, expect W (erase (d := d) A D ψ)

lemma mean_empty (ψ : Vec d L) (W : Op d L) :
    mean (d := d) ∅ ψ W = expect W ψ := by
  have h : subsetVector (d := d) ∅ ∅ ψ = ψ := by
    ext X; simp [subsetVector,weighted]
  simp [mean,erase,h,removeList]

lemma mean_insert (hx : x ∉ A) (ψ : Vec d L) (W : Op d L) :
    mean (d := d) (insert x A) ψ W = mean (d := d) A ψ W +
      ∑ D ∈ A.powerset, Remove.changeAt (d := d) x (erase (d := d) A D ψ) W := by
  rw [mean,mean,Finset.sum_powerset_insert hx,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D hd => ?_
  obtain ⟨h₁,h₂⟩ := erase_insert hx (Finset.mem_powerset.mp hd) ψ W
  rw [h₁,h₂,Remove.changeAt]; ring

lemma mean_unchanged {W : Op d L} (ψ : Vec d L) (h : OutsideCommute S W)
    (B : SetOfSites d L) (hd : Disjoint A S) :
    mean (d := d) (A ∪ B) ψ W = mean (d := d) B ψ W := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert x A hx ih =>
    rw [Finset.disjoint_insert_left] at hd
    rw [Finset.insert_union]
    by_cases hmem : x ∈ A ∪ B
    · rw [Finset.insert_eq_of_mem hmem,ih hd.2]
    rw [mean_insert hmem,ih hd.2]
    simp only [Remove.change_outside x _ h hd.1,Finset.sum_const_zero,add_zero]

lemma mean_outside {W : Op d L} (ψ : Vec d L) (h : OutsideCommute S W) (hd : Disjoint A S) :
    mean (d := d) A ψ W = expect W ψ := by
  simpa only [Finset.union_empty,mean_empty] using mean_unchanged ψ h ∅ hd

lemma mean_inside {W : Op d L} (ψ : Vec d L) (h : OutsideCommute S W) (hs : S ⊆ A) :
    mean (d := d) A ψ W = ∑ D, expect W (Ensemble.eraseBranch (d := d) ψ D) := by
  have hd : Disjoint Aᶜ S := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.mem_compl.mp hx (hs hy)
  rw [← mean_unchanged ψ h A hd,show Aᶜ ∪ A = Finset.univ by ext; simp; tauto,mean]
  simp only [whole,show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp]

lemma norm_sum (A : SetOfSites d L) (ψ : Vec d L) :
    ∑ D ∈ A.powerset, ‖erase (d := d) A D ψ‖^2 = ‖ψ‖^2 := by
  simpa only [mean,expect_one (d := d)] using
    mean_outside (d := d) ψ (OutsideCommute.one ∅) (Finset.disjoint_empty_right A)

lemma vacancies (A : SetOfSites d L) (ψ : Vec d L) (x : V d L) :
    mean (d := d) A ψ (emptyOp x) = expect (emptyOp x) ψ := by
  induction A using Finset.induction_on with
  | empty => exact mean_empty _ _
  | @insert y A hy ih =>
    rw [mean_insert hy,ih]
    simp only [Remove.vacancy_change (d := d),Finset.sum_const_zero,add_zero]

lemma doubles {A : SetOfSites d L} (ψ : Vec d L) {x : V d L} (hx : x ∈ A) :
    mean (d := d) A ψ (doubleOp x) = 0 := by
  rw [← Finset.insert_erase hx,mean_insert (Finset.notMem_erase _ _)]
  simp only [Remove.occupation_change (d := d),ite_true,Finset.sum_neg_distrib,mean,
    add_neg_cancel]

end ExactHubbard.Restore
