-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowGeometry
public import FixedU.ZBound
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace Remove

variable {d : Dim} {L : ℕ} [NeZero L]

def rest (x : V d L) (ψ : Vec d L) := ψ - doubleOp x ψ

/-- Change in the expectation after measuring the local double occupancy
and replacing a double occupation by one up electron. -/
def changeAt (x : V d L) (ψ : Vec d L) (A : Op d L) :=
  expect A (rest (d := d) x ψ) + expect A (removeDown x ψ) - expect A ψ

variable (x : V d L) (ψ : Vec d L)

lemma double_twice : doubleOp x (doubleOp x ψ) = doubleOp x ψ := by
  ext X
  simp only [double_apply (d := d)]
  split <;> rfl

lemma norm_double : ‖doubleOp x ψ‖^2 = expect (doubleOp x) ψ := by
  unfold expect
  have h := doubleOp_isSymmetric (d := d) x ψ (doubleOp x ψ)
  rw [double_twice,inner_self_eq_norm_sq_to_K] at h
  simp [← h,← Complex.ofReal_pow]

lemma mass : ‖rest (d := d) x ψ‖^2 + ‖removeDown x ψ‖^2 = ‖ψ‖^2 := by
  rw [rest,norm_sub_sq (𝕜 := ℂ), norm_sq_removeDown,norm_double]
  change ‖ψ‖^2 - 2*expect (doubleOp x) ψ + expect (doubleOp x) ψ + expect (doubleOp x) ψ = _
  unfold expect
  ring

lemma change_expand (A : Op d L) :
    changeAt (d := d) x ψ A =
      expect A (removeDown x ψ) + expect A (doubleOp x ψ) -
      (⟪doubleOp x ψ,A ψ⟫_ℂ).re - (⟪ψ,A (doubleOp x ψ)⟫_ℂ).re := by
  simp only [changeAt,rest,expect,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re]
  ring

lemma change_outside {S : SetOfSites d L} {A : Op d L} (h : OutsideCommute S A)
    (hx : x ∉ S) : changeAt (d := d) x ψ A = 0 := by
  have hf : A (removeDown x ψ) = removeDown x (A ψ) := LinearMap.congr_fun (h.removeDown hx).eq ψ
  have hd : A (doubleOp x ψ) = doubleOp x (A ψ) := LinearMap.congr_fun (h.doubleOp hx).eq ψ
  have hh : ⟪removeDown x ψ, A (removeDown x ψ)⟫_ℂ = ⟪ψ, doubleOp x (A ψ)⟫_ℂ := by
    rw [hf, ← LinearMap.adjoint_inner_right, ← Module.End.mul_apply, adjoint_removeDown_mul_self]
  rw [change_expand,expect,expect,hh,hd,← doubleOp_isSymmetric x (doubleOp x ψ),
    double_twice]
  ring

lemma double_change :
    changeAt (d := d) x ψ (doubleOp x) = -expect (doubleOp x) ψ := by
  have hz : doubleOp x (removeDown x ψ) = 0 := by
    ext X
    rw [double_apply (d := d),removeDown_apply]
    split_ifs <;> simp_all
  have hr : doubleOp x (rest (d := d) x ψ) = 0 := by
    rw [rest,map_sub,double_twice,sub_self]
  simp [changeAt,expect,hz,hr]

lemma empty_change : changeAt (d := d) x ψ (emptyOp x) = 0 := by
  have hz : emptyOp x (removeDown x ψ) = 0 := by
    ext X
    rw [empty_apply (d := d),removeDown_apply]
    split_ifs <;> simp_all
  have ht : emptyOp x (doubleOp x ψ) = 0 := by
    ext X
    rw [empty_apply (d := d),double_apply (d := d)]
    split_ifs <;> simp_all
  have hu : doubleOp x (emptyOp x ψ) = 0 := by
    ext X
    rw [double_apply (d := d),empty_apply (d := d)]
    split_ifs <;> simp_all
  rw [change_expand,expect,expect,hz,ht,doubleOp_isSymmetric x ψ (emptyOp x ψ),hu]
  simp

lemma change_add (A B : Op d L) : changeAt (d := d) x ψ (A+B) =
    changeAt (d := d) x ψ A + changeAt (d := d) x ψ B := by
  simp only [changeAt,Spin.expect_add (d := d)]
  ring

lemma change_sub (A B : Op d L) : changeAt (d := d) x ψ (A-B) =
    changeAt (d := d) x ψ A - changeAt (d := d) x ψ B := by
  simp only [changeAt,expect,LinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  ring

lemma change_scale (a : ℝ) (A : Op d L) :
    changeAt (d := d) x ψ ((a:ℂ) • A) = a * changeAt (d := d) x ψ A := by
  simp only [changeAt,expect,LinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
  ring

@[simp] lemma change_zero : changeAt (d := d) x ψ 0 = 0 := by simp [changeAt,expect]

lemma change_sum {ι : Type} (s : Finset ι) (f : ι → Op d L) :
    changeAt (d := d) x ψ (∑ i ∈ s, f i) = ∑ i ∈ s, changeAt (d := d) x ψ (f i) := by
  simp only [changeAt,expect,LinearMap.sum_apply,inner_sum,Complex.re_sum,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

lemma tail_bound (A : Op d L) (hn : ‖ψ‖ = 1) :
    changeAt (d := d) x ψ A ≤ onorm (d := d) A *
      (2 * expect (doubleOp x) ψ + 2 * ‖doubleOp x ψ‖) := by
  have h₁ := (le_abs_self _).trans (unit_cost (d := d) A (removeDown x ψ))
  have h₂ := (le_abs_self _).trans (unit_cost (d := d) A (doubleOp x ψ))
  have h₃ := (neg_le_abs _).trans (bilin_cost (d := d) A (doubleOp x ψ) ψ)
  have h₄ := (neg_le_abs _).trans (bilin_cost (d := d) A ψ (doubleOp x ψ))
  rw [norm_sq_removeDown] at h₁
  rw [norm_double] at h₂
  rw [hn] at h₃ h₄
  rw [change_expand]
  unfold expect at *
  linarith only [h₁,h₂,h₃,h₄]

end Remove

end ExactHubbard
