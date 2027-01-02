-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HopNode
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U : ℝ} {i : ℕ} {a : V d L}

lemma one_cube (h : ¬2*G.q ≤ L) (hi : i ≤ G.k) (ha : a ∈ G.centers i) (x : V d L) :
    G.χsq i a x = 1 := by
  have hq : G.q = L := by
    obtain ⟨k,hk⟩ := G.grid.divides
    have hk₁ : k ≠ 0 := by intro he; rw [he,mul_zero] at hk; exact NeZero.ne L hk
    have hk₂ : k < 2 := by
      by_contra! ht
      apply h
      exact (Nat.mul_le_mul_right _ ht).trans_eq ((Nat.mul_comm _ _).trans hk.symm)
    rw [show k = 1 by omega,mul_one] at hk
    exact hk.symm
  have hd : G.sideAt i = L :=
    le_antisymm (Nat.le_of_dvd (NeZero.pos L) (G.level_fits hi))
      (hq.ge.trans (Nat.le_mul_of_pos_left _ (G.positive i)))
  rw [χsq,G.corners_eq hi ha,subCorners,hd]
  have he : ∀ z : V d L, z ∈ cube L a := by
    intro z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => (z j - a j).val_lt⟩
  simpa only [he,Finset.filter_true] using G.grid.partition x

lemma one_cube_price (h : ¬2*G.q ≤ L) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hu : 0 < U) (Z : Interaction d) (b c : ℝ) (low : Bool) (X : Occupation d L) :
    price Z U (G.testAngle U b c i a low) X = 0 := by
  have hm : moveSum (d := d) X (G.testAngle U b c i a low) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split
    · rename_i he
      have hz := G.abs_u_exchange hu X i a (x := x) (y := y) he.2
      rw [G.one_cube h hi ha,G.one_cube h hi ha,sub_self,abs_zero,zero_div] at hz
      rw [testAngle,testAngle,sub_eq_zero.mp (abs_eq_zero.mp hz),sub_self]
      norm_num
    · rfl
  have ho : oscSum Z (G.testAngle U b c i a low) X = 0 := by
    refine Finset.sum_eq_zero fun T _ => ?_
    have hv : Osc (d := d) (G.testAngle U b c i a low) X T ^ 2 ≤ 4*0 := by
      refine osc_bound _ le_rfl fun Y hY => ?_
      have he := G.u_sub_eq_sum U hY i a 1
      simp only [G.one_cube h hi ha,sub_self,zero_mul,Finset.sum_const_zero,zero_div] at he
      simp only [testAngle,sub_eq_zero.mp he,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),le_refl]
    rw [mul_zero] at hv
    rw [le_antisymm hv (sq_nonneg _),mul_zero]
  change _ * (1/2 * moveSum (d := d) X _ + 2 * oscSum Z _ X) = 0
  rw [hm,ho,mul_zero,mul_zero,add_zero,mul_zero]

end ExactHubbard.Layout
