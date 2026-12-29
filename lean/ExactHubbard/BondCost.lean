-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BondSwap
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped InnerProductSpace ComplexConjugate
variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}

private lemma rotation_cost (c p q : ℂ) (u v : ℝ) :
    (⟪(Real.cos u : ℂ) * p, c * ((Real.cos v : ℂ) * q)⟫_ℂ).re +
    (⟪(Real.sin u : ℂ) * p, c * ((Real.sin v : ℂ) * q)⟫_ℂ).re ≤
    (⟪p,c*q⟫_ℂ).re + (‖p‖^2 + ‖q‖^2) * (‖c‖*(u-v)^2)/4 := by
  let z := (⟪p,c*q⟫_ℂ).re
  have hz : |z| ≤ ‖c‖ * ((‖p‖^2 + ‖q‖^2)/2) := by
    have h := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) p (c*q))
    rw [norm_mul] at h
    exact h.trans (by
      rw [← mul_assoc, mul_comm ‖p‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖p‖-‖q‖)]) (norm_nonneg _))
  have ht : |1 - Real.cos (u-v)| ≤ (u-v)^2/2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := u-v)]
  have he := le_abs_self (-(z*(1 - Real.cos (u-v))))
  rw [abs_neg,abs_mul] at he
  have h := he.trans (mul_le_mul hz ht (abs_nonneg _) (by positivity))
  have hid (a b : ℝ) :
      (⟪(a:ℂ)*p,c*((b:ℂ)*q)⟫_ℂ).re = a*b*z := by
    rw [mul_left_comm c, ← smul_eq_mul, ← smul_eq_mul (a := (b:ℂ)),
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    unfold z
    ring
  rw [hid,hid]
  rw [Real.cos_sub] at h
  change _ ≤ z + _
  linarith only [h]

def moveCost (x y : V d L) (β : Occupation d L → ℝ) (X : Occupation d L) :=
  ‖phase (d := d) X x y‖ * (β X - β (exchanged (d := d) X x y))^2

lemma cost_swap (x y : V d L) (β : Occupation d L → ℝ) (X : Occupation d L) :
    moveCost (d := d) x y β (exchanged (d := d) X x y) = moveCost (d := d) x y β X := by
  rw [moveCost,moveCost,phase_swap,exchange_twice,sub_sq_comm]

theorem bond_split (h : x ≠ y) (ψ : Vec d L) (β : Occupation d L → ℝ) :
    expect (bondHopD (d := d) x y) (weighted (d := d) (Real.cos ∘ β) ψ) +
    expect (bondHopD (d := d) x y) (weighted (d := d) (Real.sin ∘ β) ψ) ≤
      expect (bondHopD (d := d) x y) ψ +
        (∑ X, ‖ψ X‖^2 * moveCost (d := d) x y β X) / 2 := by
  let T := fun X => exchanged (d := d) X x y
  let F := fun X => ‖ψ X‖^2 * moveCost (d := d) x y β X
  have ht : Function.Involutive T := fun X => exchange_twice X x y
  have he : (∑ X, F (T X)) = ∑ X, F X := Equiv.sum_comp ht.toPerm F
  have ha (X : Occupation d L) := rotation_cost (phase (d := d) X x y) (ψ X)
    (ψ (T X)) (β X) (β (T X))
  have hs : ∑ X, ((‖ψ X‖^2 + ‖ψ (T X)‖^2) * moveCost (d := d) x y β X / 4) =
      (∑ X, F X)/2 := by
    calc
      _ = ∑ X, (F X + F (T X))/4 := by
        apply Finset.sum_congr rfl
        intro X _
        unfold F T
        rw [cost_swap,add_mul]
      _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib,he]; ring
  unfold expect
  simp only [PiLp.inner_apply, Complex.re_sum, hop_action _ h]
  rw [← Finset.sum_add_distrib,← hs,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun X _ => ha X)

end ExactHubbard
