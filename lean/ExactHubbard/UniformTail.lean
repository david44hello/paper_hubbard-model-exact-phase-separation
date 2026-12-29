-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout

/-- At the threshold √R, the product κ^6 √R grows as R^(1/8)
in dimension two and R^(1/4) in dimension three. Both estimates
therefore hold uniformly over all larger supports. -/
theorem rate_growth (d : Dim) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ U : ℝ in atTop, let R := polaronR d U
      let κ := rate d U
      1 ≤ R ∧ κ ∈ Set.Ioc (0:ℝ) 1 ∧
        ∀ s : ℝ, Real.sqrt R ≤ s → A ≤ κ^6 * s ∧ s ≤ (κ*s)^2 := by
  have ht : Tendsto (polaronR d) atTop atTop := by
    have h := (size_large d).comp small_exchange
    exact h.congr fun U => by
      change polaronR d (4 / exchangeJ U) = _
      rw [show 4 / exchangeJ U = U from exchange_of_inverse U]
  let a : ℝ := -(1:ℝ)/(8*d.toReal)
  have ha : a ≤ 0 := by
    unfold a
    cases d <;> norm_num [Dim.toReal]
  have hp : 0 < a * ((6:ℕ):ℝ) + 1/2 := by
    unfold a
    cases d <;> norm_num [Dim.toReal]
  have hg := (tendsto_rpow_atTop hp).comp ht
  filter_upwards [ht.eventually_ge_atTop 1, hg.eventually_ge_atTop (A+1)]
    with U hR hlarge
  let R := polaronR d U
  let κ := rate d U
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hk : 0 < κ := Real.rpow_pos_of_pos hr a
  have hk1 : κ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR ha
  have hmin : A + 1 ≤ κ^6 * Real.sqrt R := by
    change A + 1 ≤ (R ^ a)^6 * Real.sqrt R
    rw [← Real.rpow_mul_natCast hr.le, Real.sqrt_eq_rpow, ← Real.rpow_add hr]
    exact hlarge
  refine ⟨hR, ⟨hk, hk1⟩, ?_⟩
  intro s hs
  have hs₀ : 0 ≤ s := (Real.sqrt_nonneg R).trans hs
  have hbound : A + 1 ≤ κ^6 * s :=
    hmin.trans (mul_le_mul_of_nonneg_left hs (pow_nonneg hk.le 6))
  refine ⟨le_trans (le_add_of_nonneg_right zero_le_one) hbound, ?_⟩
  have h₂ : 1 ≤ κ^2 * s := by
    calc
      1 ≤ A + 1 := le_add_of_nonneg_left hA.le
      _ ≤ κ^6 * s := hbound
      _ ≤ κ^2 * s := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hk.le hk1 (by decide : (2:ℕ) ≤ 6)) hs₀
  calc
    s ≤ (κ^2 * s) * s := le_mul_of_one_le_left hs₀ h₂
    _ = (κ*s)^2 := by ring

/-- The eighth Taylor term absorbs the fourth power of the support
size into half of the exponential weight, uniformly in κ and s. -/
theorem uniform_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ κ s : ℝ, 0 ≤ κ → 0 ≤ s → s ≤ (κ*s)^2 →
      s^4 * Real.exp (κ*s/2) ≤ C * Real.exp (κ*s) := by
  have hf : (0:ℝ) < (Nat.factorial 8 : ℝ) := by norm_num [Nat.factorial]
  refine ⟨(2:ℝ)^8 * (Nat.factorial 8 : ℝ), mul_pos (by norm_num) hf, ?_⟩
  intro κ s hk hs h
  let x := κ*s/2
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hk hs) (by norm_num)
  have ht : x^8 / (Nat.factorial 8 : ℝ) ≤ Real.exp x := by
    calc
      x^8 / (Nat.factorial 8 : ℝ)
        ≤ ∑ k ∈ Finset.range 9, x^k / (Nat.factorial k : ℝ) :=
          Finset.single_le_sum (f := fun k => x^k / (Nat.factorial k : ℝ))
            (fun k _ => div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _))
            (Finset.self_mem_range_succ 8)
      _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx 9
  have hfour : s^4 ≤ (2:ℝ)^8 * (Nat.factorial 8 : ℝ) * Real.exp x := by
    calc
      s^4 ≤ ((κ*s)^2)^4 := pow_le_pow_left₀ hs h 4
      _ = (2:ℝ)^8 * x^8 := by unfold x; ring
      _ ≤ (2:ℝ)^8 * ((Nat.factorial 8 : ℝ) * Real.exp x) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀' hf).mp ht) (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  have hxx : x + x = κ*s := add_halves (κ*s)
  calc
    s^4 * Real.exp (κ*s/2)
      ≤ (2:ℝ)^8 * (Nat.factorial 8 : ℝ) * Real.exp x * Real.exp x :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_pos x).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, hxx]

end Layout

end ExactHubbard
