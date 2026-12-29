-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Joining
public import ExactHubbard.RemovalBonds
public import ExactHubbard.Tilt
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L]

def defect (x : V d L) : Op d L := emptyOp x + doubleOp x

lemma defect_apply (x : V d L) (ψ : Vec d L) (X : Occupation d L) :
    defect (d := d) x ψ X = if occupancy (d := d) X x = 1 then 0 else ψ X := by
  rw [defect,LinearMap.add_apply,PiLp.add_apply,empty_apply (d := d),double_apply (d := d),
    occupancy_pair]
  by_cases h0 : (x,0) ∈ X <;> by_cases h1 : (x,1) ∈ X <;> simp [h0,h1]

lemma idem (x : V d L) (ψ : Vec d L) :
    defect (d := d) x (defect (d := d) x ψ) = defect (d := d) x ψ := by
  ext X
  rw [defect_apply,defect_apply]; split <;> rfl

lemma symm (x : V d L) : (defect (d := d) x).IsSymmetric :=
  (emptyOp_isSymmetric x).add (doubleOp_isSymmetric x)

lemma defect_mean (x : V d L) (ψ : Vec d L) :
    expect (defect (d := d) x) ψ = expect (emptyOp x) ψ + expect (doubleOp x) ψ := by
  rw [defect,expect,LinearMap.add_apply,inner_add_right,Complex.add_re]; rfl

def retain (x : V d L) (θ : ℝ) (ψ : Vec d L) :=
  ψ + ((Real.cos θ-1:ℝ):ℂ) • defect (d := d) x ψ

def branch (x : V d L) (θ : ℝ) (ψ : Vec d L) : Fin 3 → Vec d L :=
  ![retain (d := d) x θ ψ,(Real.sin θ:ℂ) • fillUp x ψ,(Real.sin θ:ℂ) • removeDown x ψ]

def read (x : V d L) (θ : ℝ) (ψ : Vec d L) (A : Op d L) :=
  ∑ i, expect A (branch (d := d) x θ ψ i)

lemma real_scale (A : Op d L) (ψ : Vec d L) (c : ℝ) :
    expect A ((c:ℂ) • ψ) = c^2 * expect A ψ := by
  rw [expect,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,expect]
  ring

lemma expand (x : V d L) (θ : ℝ) (ψ : Vec d L) (A : Op d L) :
    read (d := d) x θ ψ A =
      expect A (retain (d := d) x θ ψ) + Real.sin θ ^ 2 *
        (expect A (fillUp x ψ) + expect A (removeDown x ψ)) := by
  unfold read
  rw [Fin.sum_univ_succ,Fin.sum_univ_two, mul_add]
  change expect A (retain (d := d) x θ ψ) + (expect A ((Real.sin θ:ℂ) • fillUp x ψ) +
    expect A ((Real.sin θ:ℂ) • removeDown x ψ)) = _
  rw [real_scale,real_scale]

lemma reduced (x : V d L) (θ : ℝ) (ψ : Vec d L) {A : Op d L}
    (hc : Commute A (defect (d := d) x)) :
    expect A (retain (d := d) x θ ψ) = expect A ψ -
      Real.sin θ^2 * expect A (defect (d := d) x ψ) := by
  have he : A (defect (d := d) x ψ) = defect (d := d) x (A ψ) := LinearMap.congr_fun hc.eq _
  have h₁ : ⟪defect (d := d) x ψ,A (defect (d := d) x ψ)⟫_ℂ =
      ⟪defect (d := d) x ψ,A ψ⟫_ℂ := by rw [he,← symm x,idem]
  have h₂ : ⟪ψ,A (defect (d := d) x ψ)⟫_ℂ =
      ⟪defect (d := d) x ψ,A ψ⟫_ℂ := by rw [he,← symm x]
  simp only [retain,expect,map_add,map_smul,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.add_re,
    Complex.re_ofReal_mul,h₁,h₂]
  linear_combination (⟪defect (d := d) x ψ,A ψ⟫_ℂ).re * Real.sin_sq_add_cos_sq θ

lemma outside (x : V d L) (θ : ℝ) (ψ : Vec d L) {A : Op d L}
    {S : SetOfSites d L} (ha : OutsideCommute S A) (hx : x ∉ S) :
    read (d := d) x θ ψ A = expect A ψ := by
  have hc : Commute A (defect (d := d) x) := (ha.emptyOp hx).add_right (ha.doubleOp hx)
  rw [expand,reduced x θ ψ hc]
  have eq : expect A (fillUp x ψ) + expect A (removeDown x ψ) =
      expect A (defect (d := d) x ψ) := by
    have hf := LinearMap.congr_fun (ha.fillUp hx).eq ψ
    have hr := LinearMap.congr_fun (ha.removeDown hx).eq ψ
    have hd := LinearMap.congr_fun hc.eq ψ
    simp only [Module.End.mul_apply] at hf hr hd
    rw [expect,expect,expect,hf,hr,hd,← LinearMap.adjoint_inner_right,
      ← LinearMap.adjoint_inner_right,← Module.End.mul_apply (LinearMap.adjoint (fillUp x)),
      ← Module.End.mul_apply (LinearMap.adjoint (removeDown x)),
      adjoint_fillUp_mul_self,adjoint_removeDown_mul_self,← symm x,idem,
      defect,LinearMap.add_apply,inner_add_left,Complex.add_re,
      emptyOp_isSymmetric x,doubleOp_isSymmetric x]
  rw [eq,sub_add_cancel]

lemma branch_mass (x : V d L) (θ : ℝ) (ψ : Vec d L) :
    ∑ i, ‖branch (d := d) x θ ψ i‖^2 = ‖ψ‖^2 := by
  simpa only [read,expect_one (d := d)] using
    outside (d := d) x θ ψ (OutsideCommute.one ∅) (Finset.notMem_empty _)

end ExactHubbard.Join
