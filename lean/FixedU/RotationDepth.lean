-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ProbeBound
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

def decayAt (n : ℕ) := 1/(1 + Real.log ((n:ℝ)+1))

theorem select_depth {a : ℝ} (ha : 1 ≤ a) :
    ∀ᶠ U : ℝ in atTop, let n := ADHH.steps U a
    1 ≤ n ∧ (1/(16*a))*U / Real.log U ^ 3 ≤ n ∧
      a * ((n:ℝ)+1) ≤ U ∧ (1/2) / Real.log U ≤ decayAt n ∧ decayAt n ≤ 1/8 := by
  let b := 6 + 2*Real.exp 7
  have hb : 0 < b := by unfold b; positivity
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hsl := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ) (by norm_num : (0:ℝ) < 1)).def
    (show 0 < 1/(8*a*b) by positivity)
  filter_upwards [hsl,eventually_ge_atTop a,Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with U hs hu hl
  intro n
  have hp := ha0.trans_le hu
  have hlog := zero_lt_one.trans_le hl
  have hlo : 1 ≤ U/a := (one_le_div ha0).mpr hu
  have hup : U/a ≤ U := div_le_self hp.le ha
  have hd : 1 ≤ 1+Real.log (U/a) := by linarith [Real.log_nonneg hlo]
  have hd' : 1 + Real.log (U/a) ≤ 2 * Real.log U := by
    linarith [Real.log_le_log (by positivity : 0 < U/a) hup]
  let v := (U/a) / (1 + Real.log (U/a))^3
  have hv : U / (8*a*Real.log U^3) ≤ v := by
    have hh := div_le_div_of_nonneg_left (by positivity : 0 ≤ U/a)
      (pow_pos (zero_lt_one.trans_le hd) 3) (pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (U/a)) hd' 3)
    refine le_trans ?_ hh
    exact le_of_eq (by field_simp;ring)
  have hv' : v ≤ U/a := div_le_self (by positivity) (one_le_pow₀ hd)
  have hbv : b ≤ v := by
    rw [Real.rpow_one,Real.norm_of_nonneg hp.le,Real.rpow_natCast] at hs
    have hs' := (Real.le_norm_self _).trans hs
    apply le_trans _ hv
    rw [le_div_iff₀ (by positivity)]
    field_simp at hs'
    linarith only [hs']
  have hb6 : 6 + 2*Real.exp 7 ≤ v := hbv
  have h6 : 6 ≤ v := by linarith [Real.exp_pos 7]
  have hf : 6 ≤ ⌊v⌋₊ := Nat.le_floor (by norm_num;exact h6)
  have hn : (n:ℝ) = (⌊v⌋₊:ℝ)-2 := by
    change ((⌊v⌋₊ - 2 : ℕ) : ℝ) = _
    rw [Nat.cast_sub (by omega : 2 ≤ ⌊v⌋₊),Nat.cast_ofNat]
  have h1 : v/2 ≤ (n:ℝ) := by linarith [Nat.lt_floor_add_one v]
  have h2 : (n:ℝ)+1 ≤ U/a := by linarith [Nat.floor_le (by linarith : 0 ≤ v)]
  have h3 : 7 ≤ Real.log ((n:ℝ)+1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have h4 : Real.log ((n:ℝ)+1) ≤ Real.log U :=
    Real.log_le_log (by positivity) (h2.trans hup)
  refine ⟨by change 1 ≤ ⌊v⌋₊ - 2; omega,?_,?_,?_,?_⟩
  · apply le_trans _ h1
    apply le_trans _ (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2))
    exact le_of_eq (by field_simp; norm_num)
  · rw [mul_comm]
    exact (le_div_iff₀ ha0).mp h2
  · rw [decayAt,div_le_div_iff₀ hlog (by linarith)]
    linarith
  · rw [decayAt,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith

theorem depth (d : Dim) {C : ℝ} (hc : 1 ≤ C) (hhop : hopCap d ≤ C) :
    ∃ M c : ℝ, 0 < M ∧ 0 < c ∧ c ≤ Real.log 2 / 2 ∧
    ∀ᶠ U : ℝ in atTop, let n := ADHH.steps U (54*Real.pi*M)
    1 ≤ n ∧ c*U / Real.log U ^ 3 ≤ n ∧ c / Real.log U ≤ decayAt n ∧
    decayAt n ≤ 1/8 ∧ Room d U C n := by
  let a := 32768*C^2
  have ha : 1 ≤ a := by unfold a; nlinarith
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let c := min (1/(16*a)) (min (1/2) (Real.log 2/2))
  have he : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨a/(54*Real.pi),c,by positivity,by unfold c;positivity,
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  rw [mul_div_cancel₀ a (by positivity : (54:ℝ)*Real.pi ≠ 0)]
  filter_upwards [select_depth ha,eventually_gt_atTop (1:ℝ)] with U h hu
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hp := zero_lt_one.trans hu
  have hl := Real.log_pos hu
  exact ⟨h1,(div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le)
    (by positivity)).trans h2,(div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hl.le).trans h4,h5,⟨hc,hhop,h3⟩⟩

end BeforeCut

end FixedU
