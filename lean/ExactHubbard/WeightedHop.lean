-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BondCost
public import FixedU.RemovalOps
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {x y : V d L}

private lemma scalar_hopping_bound (p q c : ℂ) (a b : ℝ) (hc : ‖c‖ ≤ 1) :
    -(a * b) * (⟪p, c * q⟫_ℂ).re ≤
      (a ^ 2 * ‖p‖ ^ 2 + b ^ 2 * ‖q‖ ^ 2) / 2 := by
  have hi : |(⟪p, c * q⟫_ℂ).re| ≤ ‖p‖ * ‖q‖ := by
    calc
      |(⟪p, c * q⟫_ℂ).re| ≤ ‖⟪p, c * q⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ‖p‖ * ‖c * q‖ := norm_inner_le_norm _ _
      _ = ‖p‖ * (‖c‖ * ‖q‖) := by rw [norm_mul]
      _ ≤ ‖p‖ * ‖q‖ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg p)
        calc
          ‖c‖ * ‖q‖ ≤ 1 * ‖q‖ :=
            mul_le_mul_of_nonneg_right hc (norm_nonneg q)
          _ = ‖q‖ := one_mul _
  calc
    -(a * b) * (⟪p, c * q⟫_ℂ).re ≤
        |-(a * b) * (⟪p, c * q⟫_ℂ).re| := le_abs_self _
    _ = |a| * |b| * |(⟪p, c * q⟫_ℂ).re| := by
      rw [abs_mul, abs_neg, abs_mul]
    _ ≤ |a| * |b| * (‖p‖ * ‖q‖) :=
      mul_le_mul_of_nonneg_left hi (mul_nonneg (abs_nonneg a) (abs_nonneg b))
    _ ≤ (a ^ 2 * ‖p‖ ^ 2 + b ^ 2 * ‖q‖ ^ 2) / 2 := by
      have hs := sq_nonneg (|a| * ‖p‖ - |b| * ‖q‖)
      simp only [sub_sq, mul_pow, sq_abs] at hs
      nlinarith only [hs]

private lemma weighted_defect_sum (ψ : Vec d L) (z : V d L) (c : ℝ) :
    (∑ X : Occupation d L,
      if occupancy (d := d) X z ≠ 1 then c * ‖ψ X‖ ^ 2 else 0) =
      c * (expect (emptyOp z) ψ + expect (doubleOp z) ψ) := by
  rw [emptyOp_expect_eq, doubleOp_expect_eq, mul_add,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro X _
  rw [occupancy_pair]
  by_cases h₀ : (z, (0 : Fin 2)) ∈ X <;>
    by_cases h₁ : (z, (1 : Fin 2)) ∈ X <;>
    simp [FixedU.vacant, FixedU.doublons, h₀, h₁]

private lemma hopping_expect_sum (h : x ≠ y) (ψ : Vec d L) :
    expect (bondHopD (d := d) x y) ψ =
      ∑ X : Occupation d L,
        (⟪ψ X, phase (d := d) X x y *
          ψ (exchanged (d := d) X x y)⟫_ℂ).re := by
  simp only [expect,PiLp.inner_apply,Complex.re_sum,hop_action ψ h]

theorem weighted_hopping (h : x ≠ y) (ψ : Vec d L) (a b : ℝ) :
    -(a*b) * expect (bondHopD (d := d) x y) ψ ≤
      a^2 * (expect (emptyOp x) ψ + expect (doubleOp x) ψ) +
      b^2 * (expect (emptyOp y) ψ + expect (doubleOp y) ψ) := by
  let F : Occupation d L → ℝ := fun X =>
    (if occupancy (d := d) X x ≠ 1 then a ^ 2 * ‖ψ X‖ ^ 2 else 0) +
    (if occupancy (d := d) X y ≠ 1 then b ^ 2 * ‖ψ X‖ ^ 2 else 0)
  have hF : ∀ X, 0 ≤ F X := by
    intro X
    dsimp [F]
    split_ifs <;> positivity
  have hpoint (X : Occupation d L) :
      -(a * b) *
          (⟪ψ X, phase (d := d) X x y *
            ψ (exchanged (d := d) X x y)⟫_ℂ).re ≤
        (F X + F (exchanged (d := d) X x y)) / 2 := by
    have hTx :
        occupancy (d := d) (exchanged (d := d) X x y) x =
          occupancy (d := d) X y := by
      simpa only [Equiv.swap_apply_left] using swapped_count X x y x
    have hTy :
        occupancy (d := d) (exchanged (d := d) X x y) y =
          occupancy (d := d) X x := by
      simpa only [Equiv.swap_apply_right] using swapped_count X x y y
    by_cases hxy : moves (d := d) X x y
    · have hx : occupancy (d := d) X x ≠ 1 := hxy.1
      have hy : occupancy (d := d) X y = 1 := hxy.2
      have hyx : ¬ moves (d := d) X y x := fun hh => hh.1 hy
      have hc : ‖phase (d := d) X x y‖ ≤ 1 := by
        rw [phase_norm]
        simp [hxy, hyx]
      simpa [F, hx, hy, hTx, hTy] using
        scalar_hopping_bound (ψ X) (ψ (exchanged (d := d) X x y))
          (phase (d := d) X x y) a b hc
    · by_cases hyx : moves (d := d) X y x
      · have hy : occupancy (d := d) X y ≠ 1 := hyx.1
        have hx : occupancy (d := d) X x = 1 := hyx.2
        have hc : ‖phase (d := d) X x y‖ ≤ 1 := by
          rw [phase_norm]
          simp [hxy, hyx]
        calc
          -(a * b) *
              (⟪ψ X, phase (d := d) X x y *
                ψ (exchanged (d := d) X x y)⟫_ℂ).re =
              -(b * a) *
                (⟪ψ X, phase (d := d) X x y *
                  ψ (exchanged (d := d) X x y)⟫_ℂ).re := by
                    rw [mul_comm a b]
          _ ≤ (b ^ 2 * ‖ψ X‖ ^ 2 +
              a ^ 2 * ‖ψ (exchanged (d := d) X x y)‖ ^ 2) / 2 :=
            scalar_hopping_bound (ψ X) (ψ (exchanged (d := d) X x y))
              (phase (d := d) X x y) b a hc
          _ = (F X + F (exchanged (d := d) X x y)) / 2 := by
            simp [F, hx, hy, hTx, hTy]
      · have hz : phase (d := d) X x y = 0 := by
          apply norm_eq_zero.mp
          rw [phase_norm]
          simp [hxy, hyx]
        simpa [hz] using
          (div_nonneg
            (add_nonneg (hF X) (hF (exchanged (d := d) X x y)))
            (by norm_num : (0 : ℝ) ≤ 2))
  let e : Occupation d L ≃ Occupation d L :=
    { toFun := fun X => exchanged (d := d) X x y
      invFun := fun X => exchanged (d := d) X x y
      left_inv := fun X => exchange_twice X x y
      right_inv := fun X => exchange_twice X x y }
  have hswap :
      (∑ X : Occupation d L, F (exchanged (d := d) X x y)) = ∑ X, F X := by
    exact e.sum_comp F
  have hsumF :
      (∑ X : Occupation d L, (F X + F (exchanged (d := d) X x y)) / 2) =
        ∑ X, F X := by
    calc
      (∑ X : Occupation d L, (F X + F (exchanged (d := d) X x y)) / 2) =
          (∑ X : Occupation d L, (F X + F (exchanged (d := d) X x y))) / 2 := by
            simp only [div_eq_mul_inv]
            rw [Finset.sum_mul]
      _ = ((∑ X : Occupation d L, F X) +
          (∑ X : Occupation d L, F (exchanged (d := d) X x y))) / 2 := by
            rw [Finset.sum_add_distrib]
      _ = ∑ X, F X := by
        rw [hswap]
        ring
  calc
    -(a * b) * expect (bondHopD (d := d) x y) ψ =
        ∑ X : Occupation d L,
          -(a * b) *
            (⟪ψ X, phase (d := d) X x y *
              ψ (exchanged (d := d) X x y)⟫_ℂ).re := by
                rw [hopping_expect_sum h ψ, Finset.mul_sum]
    _ ≤ ∑ X : Occupation d L,
        (F X + F (exchanged (d := d) X x y)) / 2 :=
      Finset.sum_le_sum fun X _ => hpoint X
    _ = ∑ X, F X := hsumF
    _ = a ^ 2 * (expect (emptyOp x) ψ + expect (doubleOp x) ψ) +
        b ^ 2 * (expect (emptyOp y) ψ + expect (doubleOp y) ψ) := by
      simp only [F, Finset.sum_add_distrib]
      rw [weighted_defect_sum, weighted_defect_sum]

end ExactHubbard.Leaf
