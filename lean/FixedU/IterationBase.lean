-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.StepGain
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L N j : ℕ} [NeZero L] {U C : ℝ}

def radiusAt (N j : ℕ) := 1 - (j:ℝ) / (2*((N:ℝ)+1))

def priceAt (U C : ℝ) (j : ℕ) := 768*C^2/U * (1/2)^j

def after (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : ℕ → Family d L
  | 0 => rotate U hops
  | j+1 => rotate U (after d L U j)

structure Room (d : Dim) (U C : ℝ) (N : ℕ) : Prop where
  one : 1 ≤ C
  hop : hopCap d ≤ C
  large : 32768*C^2*((N:ℝ)+1) ≤ U

namespace Room
variable (h : Room d U C N)
include h

lemma positive : 0 < U := by
  have hc := zero_lt_one.trans_le h.one
  exact lt_of_lt_of_le (by positivity) h.large

lemma big : 16384*C ≤ U := by
  have hc := h.one
  have hh : 0 ≤ C^2 * N := by positivity
  nlinarith [h.large]

lemma size : 768*C^2/U ≤ 1/2 := by
  rw [div_le_iff₀ h.positive]
  have hh : 0 ≤ C^2 * N := by positivity
  nlinarith [h.large]

lemma price (j : ℕ) : 0 ≤ priceAt U C j ∧ priceAt U C j ≤ 1/2 := by
  have hu := h.positive
  unfold priceAt
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num : (1:ℝ)/2 ≤ 1))).trans h.size⟩

lemma gap (j : ℕ) : 4096*C ≤ U * (radiusAt N j - radiusAt N (j+1)) := by
  have hc := h.one
  have hc' : C ≤ C^2 := by nlinarith
  have he : radiusAt N j - radiusAt N (j+1) = 1 / (2*((N:ℝ)+1)) := by
    unfold radiusAt
    push_cast
    ring
  rw [he,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hx : 0 ≤ C*((N:ℝ)+1) := by positivity
  linarith only [hx,h.large,mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ (N:ℝ)+1)]

lemma hop_rate (L : ℕ) [NeZero L] :
    stepRate 2 1 U (hops : Family d L) ≤ 64*C/U ∧ 64*C/U ≤ 1/2 := by
  have hc := (hops_weight d L).trans h.hop
  have hoff := (high_bound 2 (hops : Family d L)).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))
  refine ⟨(step_ratio h.positive (by norm_num : (1:ℝ) < 2) _).trans ?_,?_⟩
  · rw [show (2:ℝ)-1 = 1 by norm_num,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [hoff]) h.positive.le
  · rw [div_le_iff₀ h.positive]
    linarith [h.one,h.big]

lemma first_error (L : ℕ) [NeZero L] :
    weight 1 (diag (after d L U 0) - second d L U) ≤ 24576*C^3/U^2 := by
  have hh := h.hop_rate L
  apply (first_remainder (hh.1.trans hh.2)).trans
  apply (mul_le_mul (pow_le_pow_left₀ (step_nonneg (by norm_num) U _) hh.1 2)
    (mul_le_mul_of_nonneg_left ((hops_weight d L).trans h.hop) (by norm_num))
    (mul_nonneg (by norm_num) (weight_nn _ _)) (sq_nonneg _)).trans_eq
  ring

lemma start (L : ℕ) [NeZero L] :
    SupportedFamily (after d L U 0) ∧
    weight 1 (after d L U 0) + priceAt U C 0 ≤ 2*C ∧
    weight 1 (high (after d L U 0)) ≤ priceAt U C 0 := by
  have hh := h.hop_rate L
  have hh' := hh.1.trans hh.2
  have hw := (hops_weight d L).trans h.hop
  have hu := h.positive
  have hc := h.one
  have hx : weight 1 (after d L U 0 - diag hops) ≤ 384*C^2/U := by
    refine (step_small (hop_family d L) zero_le_one (by norm_num) hh').trans ?_
    exact (mul_le_mul hh.1 (mul_le_mul_of_nonneg_left hw (by norm_num))
      (mul_nonneg (by norm_num) (weight_nn _ _)) (by positivity)).trans_eq (by ring)
  refine ⟨rotation_supported (hop_family d L) zero_le_one (by norm_num) hh',?_,?_⟩
  · have hb := weight_add 1 (after d L U 0 - diag hops) (diag hops)
    rw [sub_add_cancel] at hb
    have hd := (diag_bound 1 (hops : Family d L)).trans ((weight_mono (by norm_num : (1:ℝ) ≤ 2) _).trans hw)
    rw [priceAt,pow_zero,mul_one]
    have hs := h.size
    simp only [div_eq_mul_inv] at hs hx ⊢
    linarith only [hb,hx,hd,hs,hc]
  · rw [priceAt,pow_zero,mul_one]
    simp only [div_eq_mul_inv] at hx ⊢
    linarith only [hx,off_error 1 (hops : Family d L) (after d L U 0)]

end Room

lemma radius_ge (hj : j ≤ N) : 1/2 ≤ radiusAt N j := by
  rw [radiusAt,le_sub_comm,div_le_iff₀ (by positivity)]
  linarith [show (j:ℝ) ≤ N by exact_mod_cast hj]

lemma radius_drop (N j : ℕ) : radiusAt N (j+1) < radiusAt N j := by
  unfold radiusAt
  exact sub_lt_sub_left (div_lt_div_of_pos_right (by simp) (by positivity)) _

lemma price_succ (U C : ℝ) (j : ℕ) : priceAt U C (j+1) = priceAt U C j / 2 := by
  rw [priceAt,priceAt,pow_succ]
  ring

end BeforeCut

end FixedU
