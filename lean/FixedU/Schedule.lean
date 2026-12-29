-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Regular
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

def input (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : ℕ → Family d L
  | 0 => hops
  | j+1 => after d L U j

def genAt (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (j : ℕ) :=
  generator U (input d L U j)

def expo (N : ℕ) : ℕ → ℝ
  | 0 => 2
  | j+1 => radiusAt N j

lemma input_rotate (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (j : ℕ) :
    after d L U j = rotate U (input d L U j) := by cases j <;> rfl

lemma gen_first (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    genAt d L U 0 = first d L U := (first_eq_smul_inverseD_hops _).symm

namespace Room
variable {d : Dim} {N j : ℕ} {U C : ℝ} (h : Room d U C N)
include h

lemma valid_step (L : ℕ) [NeZero L] (hj : j ≤ N) :
    0 ≤ expo N (j+1) ∧ expo N (j+1) < expo N j ∧
    stepRate (expo N j) (expo N (j+1)) U (input d L U j) ≤ 1/2 := by
  cases j with
  | zero =>
    simp only [expo,radiusAt,input,Nat.cast_zero,zero_div,sub_zero]
    exact ⟨zero_le_one,by norm_num,(h.hop_rate L).1.trans (h.hop_rate L).2⟩
  | succ j =>
    have hw := (h.stage L (Nat.le_of_succ_le hj)).small
    exact ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans (radius_ge hj),radius_drop N j,
      (scale_step h.positive h.one (radius_drop N j) (h.gap j) hw
        ((h.price j).2.trans (by norm_num))).2⟩

lemma regular_input (L : ℕ) [NeZero L] (hj : j ≤ N+1) : Regular (input d L U j) := by
  induction j with
  | zero => exact regular_hops d L
  | succ j ih =>
    have hj' := Nat.le_of_succ_le_succ hj
    obtain ⟨h0,hk,hr⟩ := h.valid_step L hj'
    rw [input,input_rotate]
    exact (ih (by omega)).rotate h0 hk hr

lemma regular_after (L : ℕ) [NeZero L] (hj : j ≤ N) : Regular (after d L U j) :=
  h.regular_input L (Nat.succ_le_succ hj)

lemma genBound (L : ℕ) [NeZero L] (hj : j ≤ N) :
    weight (expo N j) (genAt d L U j) ≤ 4*C/U * ((2:ℝ)/3)^j := by
  have hc := h.one
  have hu := h.positive
  apply (generator_weight _ hu _).trans
  cases j with
  | zero =>
    have ha := (high_bound 2 (hops : Family d L)).trans
      (mul_le_mul_of_nonneg_left ((hops_weight d L).trans h.hop) (by norm_num))
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2/U)).trans_eq ?_
    ring
  | succ j =>
    have hs := (h.stage L (Nat.le_of_succ_le hj)).small
    have hp : priceAt U C j ≤ 1/2 * ((2:ℝ)/3)^j :=
      mul_le_mul h.size (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (by norm_num)
    refine (mul_le_mul_of_nonneg_left (hs.trans hp) (by positivity : 0 ≤ 2/U)).trans ?_
    rw [pow_succ]
    have hn : 0 ≤ ((2:ℝ)/3)^j * U⁻¹ := by positivity
    simp only [div_eq_mul_inv] at hn ⊢
    linarith only [hn,mul_le_mul_of_nonneg_right hc hn]

end Room

end BeforeCut

end FixedU
