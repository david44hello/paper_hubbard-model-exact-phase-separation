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
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
    {ψ : Vec d L} {x : V d L}

def channel (x : V d L) (W : Op d L) :=
  let P := (1 : Op d L) - doubleOp x
  LinearMap.adjoint P * W * P + LinearMap.adjoint (removeDown x) * W * removeDown x

lemma channel_eval (ψ : Vec d L) (x : V d L) (W : Op d L) :
    expect (channel (d := d) x W) ψ = expect W ψ + Remove.changeAt (d := d) x ψ W := by
  simp only [channel,Remove.changeAt,Remove.rest,expect,LinearMap.add_apply,
    Module.End.mul_apply,inner_add_right,LinearMap.adjoint_inner_right,
    LinearMap.sub_apply,Module.End.one_apply,Complex.add_re]
  ring

lemma mean_next (hx : x ∉ A) (ψ : Vec d L) (W : Op d L) :
    Restore.mean (d := d) (insert x A) ψ W =
      Restore.mean (d := d) A ψ (channel (d := d) x W) := by
  rw [mean_insert hx]
  simp only [Restore.mean,channel_eval,Finset.sum_add_distrib]

lemma mean_union (h : Disjoint A B) (ψ : Vec d L) (W : Op d L) :
    Restore.mean (d := d) (A ∪ B) ψ W =
      ∑ D ∈ B.powerset, Restore.mean (d := d) A (erase (d := d) B D ψ) W := by
  induction A using Finset.induction_on generalizing W with
  | empty => simp only [Finset.empty_union,mean_empty]; rfl
  | @insert x A hx ih =>
    obtain ⟨hb,hd⟩ := Finset.disjoint_insert_left.mp h
    rw [Finset.insert_union,mean_next (by simp [hx,hb]),ih hd]
    exact Finset.sum_congr rfl fun _ _ => (mean_next hx _ _).symm

lemma mean_single (h : ∀ x ∈ A, doubleOp x ψ = 0) (W : Op d L) :
    Restore.mean (d := d) A ψ W = expect W ψ := by
  induction A using Finset.induction_on generalizing W with
  | empty => exact mean_empty _ _
  | @insert x A hx ih =>
    have he := h x (Finset.mem_insert_self _ _)
    have hz : removeDown x ψ = 0 := by
      apply norm_eq_zero.mp
      have hm := norm_sq_removeDown (d := d) x ψ
      rw [expect,he,inner_zero_right] at hm
      have hm' : ‖removeDown x ψ‖^2 = 0 := by simpa using hm
      exact sq_eq_zero_iff.mp hm'
    rw [mean_next hx,ih (fun y hy => h y (Finset.mem_insert_of_mem hy)),channel_eval]
    simp [Remove.changeAt,Remove.rest,he,hz,expect]

theorem record_both (h : Disjoint A B)
    (hz : ∀ x ∉ A ∪ B, doubleOp x ψ = 0) (W : Op d L) :
    ∑ D, expect W (Ensemble.eraseBranch (d := d) ψ D) =
      ∑ D ∈ B.powerset, ∑ E ∈ A.powerset,
        expect W (erase (d := d) A E (erase (d := d) B D ψ)) := by
  have he : ∀ Y : Op d L, Restore.mean (d := d) ((A ∪ B) ∪ (A ∪ B)ᶜ) ψ Y =
      Restore.mean (d := d) (A ∪ B) ψ Y := by
    generalize hm : A ∪ B = S at *
    have hc : ∀ x ∈ Sᶜ, doubleOp x ψ = 0 := fun x hx => hz x (Finset.mem_compl.mp hx)
    clear hm hz
    have ht (T : SetOfSites d L) (hd : Disjoint T Sᶜ) (Y : Op d L) :
        Restore.mean (d := d) (T ∪ Sᶜ) ψ Y = Restore.mean (d := d) T ψ Y := by
      induction T using Finset.induction_on generalizing Y with
      | empty => rw [Finset.empty_union,mean_empty,mean_single hc]
      | @insert x T hx ih =>
        obtain ⟨hn,hi⟩ := Finset.disjoint_insert_left.mp hd
        rw [Finset.insert_union,mean_next (by simp [hx,hn]),mean_next hx,ih hi]
    exact ht S (Finset.disjoint_left.mpr fun _ hx hxc => Finset.mem_compl.mp hxc hx)
  have hu : (A ∪ B) ∪ (A ∪ B)ᶜ = Finset.univ := by ext; simp; tauto
  have hh := he W
  rw [hu,mean_union h] at hh
  simpa only [Restore.mean,whole,show (Finset.univ : SetOfSites d L).powerset =
    Finset.univ by ext; simp] using hh

end ExactHubbard.Coherent
