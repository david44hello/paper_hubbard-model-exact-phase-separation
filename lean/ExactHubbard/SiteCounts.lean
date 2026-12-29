-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SiteHops
public import ExactHubbard.Short
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {x y z : V d L}

lemma triggered {A : Op d L} (ha : ∀ φ : Vec d L, A (defect (d := d) x φ) = A φ)
    (hs : A.IsSymmetric) (θ : ℝ) (ψ : Vec d L) :
    read (d := d) x θ ψ A = Real.cos θ ^ 2 * expect A ψ := by
  have hcomm : Commute A (defect (d := d) x) := by
    have he : A * defect (d := d) x = A := LinearMap.ext ha
    have hrev := congrArg star he
    rw [star_mul,LinearMap.star_eq_adjoint,LinearMap.star_eq_adjoint,
      adjoint_eq_of_isSymmetric hs,adjoint_eq_of_isSymmetric (symm x)] at hrev
    exact he.trans hrev.symm
  have hz {φ : Vec d L} (h : defect (d := d) x φ = 0) : expect A φ = 0 := by
    rw [expect,← ha φ,h]; simp
  have he : expect A (defect (d := d) x ψ) = expect A ψ := by
    rw [expect,ha,← hs,ha,hs]; rfl
  rw [expand,reduced _ _ _ hcomm,he,hz (inserted (d := d) x ψ).1,
    hz (inserted (d := d) x ψ).2]
  linear_combination -expect A ψ * Real.sin_sq_add_cos_sq θ

lemma on_empty (x : V d L) (θ : ℝ) (ψ : Vec d L) :
    read (d := d) x θ ψ (emptyOp x) = Real.cos θ ^ 2 * expect (emptyOp x) ψ := by
  apply triggered _ (emptyOp_isSymmetric x)
  intro φ
  ext X
  rw [empty_apply (d := d),empty_apply (d := d),defect_apply,occupancy_pair]
  by_cases h0 : (x,0) ∈ X <;> by_cases h1 : (x,1) ∈ X <;> simp [h0,h1]

lemma on_double (x : V d L) (θ : ℝ) (ψ : Vec d L) :
    read (d := d) x θ ψ (doubleOp x) = Real.cos θ ^ 2 * expect (doubleOp x) ψ := by
  apply triggered _ (doubleOp_isSymmetric x)
  intro φ
  ext X
  rw [double_apply (d := d),double_apply (d := d),defect_apply,occupancy_pair]
  by_cases h0 : (x,0) ∈ X <;> by_cases h1 : (x,1) ∈ X <;> simp [h0,h1]

lemma commutes (x y z : V d L) :
    Commute (singletOp x y) (defect (d := d) z) := by
  let β (X : Occupation d L) : ℝ := if occupancy (d := d) X z = 1 then 0 else 1
  have hn : numberOnly (d := d) β := fun X Y h => by unfold β; rw [h z]
  have he : defect (d := d) z = maskOp (d := d) β := by
    ext ψ X
    rw [defect_apply]
    change _ = (β X:ℂ) * ψ X
    unfold β
    split <;> simp
  rw [he]; exact singlet_commutes hn x y

lemma defect_norm (x : V d L) (ψ : Vec d L) :
    ‖defect (d := d) x ψ‖^2 = expect (defect (d := d) x) ψ := by
  have h := symm x ψ (defect (d := d) x ψ)
  rw [idem,inner_self_eq_norm_sq_to_K] at h
  simp [expect,← h,← Complex.ofReal_pow]

lemma spin_change (x y z : V d L) (θ : ℝ) (ψ : Vec d L) :
    |read (d := d) z θ ψ (singletOp x y) - expect (singletOp x y) ψ| ≤
      26 * expect (defect (d := d) z) ψ := by
  have hb (φ : Vec d L) : |expect (singletOp x y) φ| ≤ 13 * ‖φ‖^2 :=
    (unit_cost (d := d) _ _).trans
      (mul_le_mul_of_nonneg_right (Pair.singlet_size _ _) (sq_nonneg _))
  have h₁ := hb (fillUp z ψ)
  have h₂ := hb (removeDown z ψ)
  have h₃ := hb (defect (d := d) z ψ)
  rw [norm_sq_fillUp] at h₁
  rw [norm_sq_removeDown] at h₂
  rw [defect_norm,defect_mean] at h₃
  rw [expand,reduced _ _ _ (commutes x y z),defect_mean,
    show ∀ a b c t : ℝ, a-t*b+t*c-a=t*(c-b) by intros; ring,abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (Real.cos θ)])) ?_
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end ExactHubbard.Join
