-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ChargeScale
public import FixedU.CutResidual
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace BeforeCut

def radius (d : Dim) (U : ℝ) : ℕ := ⌊Real.sqrt (polaronR d U)⌋₊

lemma radius_growth (d : Dim) :
    ∀ᶠ U : ℝ in atTop, 3 ≤ radius d U ∧
      U ^ ((1:ℝ)/10) ≤ 4 * (radius d U:ℝ) := by
  filter_upwards [eventually_ge_atTop (4:ℝ),long_scale.eventually_ge_atTop 9] with U hu hR
  have hp : 0 < U := by linarith
  have hr := radius_order d hu
  have hs : 3 ≤ Real.sqrt (polaronR d U) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hf := Nat.lt_floor_add_one (Real.sqrt (polaronR d U))
  have hpower : U ^ ((1:ℝ)/10) ≤ 2 * Real.sqrt (polaronR d U) := by
    by_contra! hbad
    have hlt := pow_lt_pow_left₀ hbad (by positivity) (by decide : (10:ℕ) ≠ 0)
    rw [← Real.rpow_mul_natCast hp.le,
      show ((1:ℝ)/10)*(↑(10:ℕ):ℝ) = 1 by norm_num,Real.rpow_one,mul_pow,
      show (10:ℕ) = 2*5 by decide,pow_mul (Real.sqrt _),Real.sq_sqrt (by linarith)] at hlt
    have h3 := radius_identity .d3 hp
    rw [← pow_add,show 2+Dim.d3.toNat = 5 by decide] at h3
    have h5 := pow_le_pow_left₀ (by linarith : 0 ≤ polaronR .d3 U) hr 5
    norm_num at hlt
    linarith only [h3,h5,hlt,hp]
  exact ⟨Nat.le_floor (by norm_num;exact hs),by unfold radius; linarith only [hs,hf,hpower]⟩

lemma steps_geometric (n : ℕ) : ((2:ℝ)/3)^n ≤ Real.exp (-(n:ℝ)/3) := by
  have he : (2:ℝ)/3 ≤ Real.exp (-(1:ℝ)/3) := by
    linarith only [Real.add_one_le_exp (-(1:ℝ)/3)]
  refine (pow_le_pow_left₀ (by norm_num) he n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem remainder_at_top (d : Dim) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ U : ℝ in atTop, ∀ (κ : ℝ) (n : ℕ),
    c / Real.log U ≤ κ → c * U / Real.log U ^ 3 ≤ n →
      0 < κ ∧ 1 ≤ κ * U^2 ∧ 3 ≤ radius d U ∧
      ((2:ℝ)/3)^n + C * Real.exp (-(κ * (radius d U:ℝ))) ≤ remainder U := by
  filter_upwards [cutoff_error (c/4) C (by positivity) hC,radius_growth d,
    eventually_gt_atTop (1:ℝ),eventually_ge_atTop (1/c)] with U he hr h1 h2
  intro κ n hk hn
  have hu : 0 < U := by linarith
  have hl := Real.log_pos h1
  have hkp := (div_pos hc hl).trans_le hk
  refine ⟨hkp,?_,hr.1,?_⟩
  · have hh := (div_le_iff₀ hl).mp hk
    have h3 := (div_le_iff₀ hc).mp h2
    have h4 : Real.log U ≤ U := by linarith [Real.log_le_sub_one_of_pos hu]
    linarith only [h3,mul_le_mul_of_nonneg_right hh hu.le,
      mul_le_mul_of_nonneg_right h4 (mul_pos hkp hu).le]
  apply le_trans _ he
  apply add_le_add
  · apply (steps_geometric n).trans
    rw [Real.exp_le_exp]
    rw [show c/4*U/Real.log U^3 = (c*U/Real.log U^3)/4 by ring]
    linarith only [hn,Nat.cast_nonneg (α := ℝ) n]
  · apply mul_le_mul_of_nonneg_left _ hC.le
    rw [Real.exp_le_exp,neg_le_neg_iff]
    calc
      _ ≤ c/4 * (4 * (radius d U:ℝ)) / Real.log U := by gcongr; exact hr.2
      _ = c / Real.log U * radius d U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)

end BeforeCut

end FixedU
