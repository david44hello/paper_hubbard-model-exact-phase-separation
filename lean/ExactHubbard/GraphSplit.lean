-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerGraph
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
variable {d : Dim} {L : ℕ} [NeZero L] {I J : SetOfSites d L}

def touches (A : SetOfSites d L) :=
  (bonds d L Finset.univ).filter fun e => e.1 ∈ A ∨ e.2 ∈ A

lemma touch_sum_eq (A : SetOfSites d L) (f : V d L → V d L → ℝ) :
    graphSum (d := d) (touching d A) f = ∑ e ∈ touches (d := d) A, f e.1 e.2 := by
  rw [touches,bonds,Finset.sum_filter,Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have he : (touching d A).Adj x y ↔ (x ∈ A ∨ y ∈ A) ∧ (torusGraph d.toNat L).Adj x y := Iff.rfl
  simp only [he]
  split_ifs <;> first | rfl | tauto

lemma bond_partition (h : Gap (d := d) I J) :
    bonds d L Finset.univ = (bonds d L I ∪ bonds d L J) ∪ touches (d := d) (I ∪ J)ᶜ := by
  ext ⟨x,y⟩
  simp only [touches,bonds,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,
    Finset.mem_compl,Finset.mem_union,true_and]
  by_cases ha : (torusGraph d.toNat L).Adj x y
  · have h₁ : x ∈ I → y ∉ J := fun hx hy => h.space x hx y hy ha
    have h₂ : y ∈ I → x ∉ J := fun hy hx => h.space y hy x hx ha.symm
    tauto
  tauto

lemma bond_split (h : Gap (d := d) I J) (f : V d L → V d L → ℝ) :
    ∑ e ∈ bonds d L Finset.univ, f e.1 e.2 =
      (∑ e ∈ bonds d L I, f e.1 e.2) + (∑ e ∈ bonds d L J, f e.1 e.2) +
      graphSum (d := d) (touching d (I ∪ J)ᶜ) f := by
  have hd : Disjoint (bonds d L I) (bonds d L J) := by
    refine Finset.disjoint_left.mpr fun e hi hj => Finset.disjoint_left.mp h.disjoint
      (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).1
  have hc : Disjoint (bonds d L I ∪ bonds d L J) (touches (d := d) (I ∪ J)ᶜ) := by
    refine Finset.disjoint_left.mpr fun e h₁ h₂ => ?_
    simp only [touches,bonds,Finset.mem_filter,Finset.mem_product,Finset.mem_univ,
      Finset.mem_compl,Finset.mem_union,true_and] at h₁ h₂
    tauto
  rw [bond_partition h,Finset.sum_union hc,Finset.sum_union hd,touch_sum_eq]

lemma kinetic_split (h : Gap (d := d) I J) (F : TJConf (V d L) → ℂ) :
    kinetic d Finset.univ F = kinetic d I F + kinetic d J F +
      kin (stdSign _) (touching d (I ∪ J)ᶜ) F :=
  bond_split h (fun x y => ordCost (stdSign _) x y F)

lemma singlet_split (h : Gap (d := d) I J) (F : TJConf (V d L) → ℂ) :
    singlets d Finset.univ F = singlets d I F + singlets d J F +
      qf (exchangeMat (touching d (I ∪ J)ᶜ)) F := by
  rw [singlets,singlets,singlets,Compare.qf_exchangeMat]
  have he := bond_split h (fun x y => qf (singletMat x y) F)
  unfold graphSum at he
  linarith only [he]

end ExactHubbard.Coherent
