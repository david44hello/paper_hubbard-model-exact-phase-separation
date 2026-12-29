-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DistinctChannel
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

open Restore Join
variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}
    {A : SetOfSites d L} (θ : ℝ) (ψ : Vec d L) (W : Op d L)

lemma fill_single (x : V d L) :
    doubleOp x (fillUp x ψ) = 0 ∧ emptyOp x (fillUp x ψ) = 0 := by
  constructor <;> ext X
  · rw [double_apply (d := d),fillUp_apply]; split_ifs <;> simp_all
  · rw [empty_apply (d := d),fillUp_apply]; split_ifs <;> simp_all

lemma down_single (x : V d L) :
    doubleOp x (removeDown x ψ) = 0 ∧ emptyOp x (removeDown x ψ) = 0 := by
  constructor <;> ext X
  · rw [double_apply (d := d),removeDown_apply]; split_ifs <;> simp_all
  · rw [empty_apply (d := d),removeDown_apply]; split_ifs <;> simp_all

lemma clean_channel {v : Vec d L} (h : doubleOp x v = 0) :
    expect (channel (d := d) x W) v = expect W v := by
  rw [channel_expect,Remove.rest,h,sub_zero,removeDown,Module.End.mul_apply,h,map_zero]
  simp [expect]

lemma clean_read {v : Vec d L} (hd : doubleOp x v = 0) (he : emptyOp x v = 0) :
    Join.read (d := d) x θ v W = expect W v := by
  rw [expand,retain,defect,LinearMap.add_apply,he,hd,fillUp,removeDown,
    Module.End.mul_apply,Module.End.mul_apply,he,hd]
  simp [expect]

lemma read_same_site (x : V d L) :
    Join.read (d := d) x θ ψ (channel (d := d) x W) =
      Join.read (d := d) x θ (Remove.rest (d := d) x ψ) W +
      Join.read (d := d) x θ (removeDown x ψ) W := by
  have he : emptyOp x (doubleOp x ψ) = 0 := by
    ext X
    rw [empty_apply (d := d),double_apply (d := d)]
    split_ifs <;> simp_all
  have hd : doubleOp x (emptyOp x ψ) = 0 := by
    ext X
    rw [double_apply (d := d),empty_apply (d := d)]
    split_ifs <;> simp_all
  have hc : doubleOp x (retain (d := d) x θ ψ) =
      (Real.cos θ:ℂ) • doubleOp x ψ := by
    rw [retain,map_add,map_smul,defect,LinearMap.add_apply,map_add,hd,Remove.double_twice,
      zero_add,Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
    abel
  have hr : Remove.rest (d := d) x (retain (d := d) x θ ψ) =
      retain (d := d) x θ (Remove.rest (d := d) x ψ) :=
    (retain_node θ ψ (P := 1 - doubleOp x)
      ((Commute.one_right _).sub_right (by
        rw [commute_iff_eq]
        ext1 v
        ext X
        simp only [Module.End.mul_apply,defect_apply,double_apply (d := d)]
        split_ifs <;> simp))).symm
  have hv : removeDown x (retain (d := d) x θ ψ) = (Real.cos θ:ℂ) • removeDown x ψ := by
    rw [removeDown,Module.End.mul_apply,hc,map_smul]; rfl
  have hf : fillUp x (Remove.rest (d := d) x ψ) = fillUp x ψ := by
    rw [Remove.rest,map_sub,fillUp,Module.End.mul_apply,Module.End.mul_apply,he,map_zero,sub_zero]
  have hz : removeDown x (Remove.rest (d := d) x ψ) = 0 := by
    rw [Remove.rest,removeDown,Module.End.mul_apply,map_sub,Remove.double_twice,sub_self,map_zero]
  rw [clean_read θ W (down_single ψ x).1 (down_single ψ x).2,expand,expand,channel_expect,
    hr,hv,real_scale,clean_channel W (fill_single ψ x).1,clean_channel W (down_single ψ x).1,
    hf,hz]
  have h0 : expect W 0 = 0 := by simp [expect]
  rw [h0]
  linear_combination expect W (removeDown x ψ) * Real.sin_sq_add_cos_sq θ

theorem read_after (x y : V d L) :
    Join.read (d := d) x θ ψ (channel (d := d) y W) =
      Join.read (d := d) x θ (Remove.rest (d := d) y ψ) W +
      Join.read (d := d) x θ (removeDown y ψ) W := by
  by_cases h : x = y
  · subst y; exact read_same_site θ ψ W x
  exact read_other_site θ ψ W h

end ExactHubbard.Coherent
