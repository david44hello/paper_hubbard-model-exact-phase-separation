-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.IterationBase
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L N j : ℕ} [NeZero L] {U C : ℝ}

/-- The budget for later corrections is held at exponent 1/4 while the
iteration itself stays above 1/2. -/
def diagonalBudget (U C : ℝ) :=
  24576*C^3/U^2 + 3072*C/U * priceAt U C 0

structure Stage (d : Dim) (L : ℕ) [NeZero L] (U C : ℝ) (N j : ℕ) : Prop where
  supported : SupportedFamily (after d L U j)
  bulk : weight (radiusAt N j) (after d L U j) + priceAt U C j ≤ 2*C
  small : weight (radiusAt N j) (high (after d L U j)) ≤ priceAt U C j
  close : weight (1/4) (diag (after d L U j) - second d L U) +
    3072*C/U * priceAt U C j ≤ diagonalBudget U C

namespace Room
variable (h : Room d U C N)
include h

lemma initial (L : ℕ) [NeZero L] : Stage d L U C N 0 := by
  obtain ⟨ha,hb,hc⟩ := h.start L
  have he : radiusAt N 0 = 1 := by simp [radiusAt]
  refine ⟨ha,by rw [he]; exact hb,by rw [he];exact hc,?_⟩
  exact add_le_add ((weight_mono (by norm_num : (1:ℝ)/4 ≤ 1) _).trans (h.first_error L)) le_rfl

lemma advance (hj : j < N) (s : Stage d L U C N j) : Stage d L U C N (j+1) := by
  let A := after d L U j
  let t := radiusAt N j
  let t' := radiusAt N (j+1)
  have ht : 1/2 ≤ t := radius_ge hj.le
  have ht' : 0 ≤ t' := (by norm_num : (0:ℝ) ≤ 1/2).trans (radius_ge hj)
  have hd : t' < t := radius_drop N j
  have hv := h.price j
  have hv' : priceAt U C j ≤ 1 := hv.2.trans (by norm_num)
  have hw : weight t A ≤ 2*C := (le_add_of_nonneg_right hv.1).trans s.bulk
  have hr := (scale_step h.positive h.one hd (h.gap j) s.small hv').2
  have hx := rotation_gain h.positive h.one ht' hd (h.gap j) s.supported hw s.small hv'
  have he : after d L U (j+1) = rotate U A := rfl
  refine ⟨rotation_supported s.supported ht' hd hr,?_,?_,?_⟩
  · have hu := weight_add t' (rotate U A - diag A) (diag A)
    rw [sub_add_cancel] at hu
    have ha := (diag_bound t' A).trans (weight_mono hd.le A)
    rw [he,price_succ]
    change weight t' (rotate U A) + _ ≤ _
    have hbulk : weight t A + priceAt U C j ≤ 2*C := s.bulk
    change weight t' (rotate U A - diag A) ≤ _ at hx
    linarith only [hu,ha,hx,hbulk,hv.1]
  · rw [he,price_succ]
    change weight t' (high (rotate U A)) ≤ _
    change weight t' (rotate U A - diag A) ≤ _ at hx
    linarith only [hx,off_error t' A (rotate U A),hv.1]
  · have hb := rotation_drift h.positive h.one ht h.big s.supported hw s.small hv'
    have ha := weight_add (1/4) (diag (rotate U A) - diag A) (diag A - second d L U)
    rw [sub_add_sub_cancel] at ha
    rw [he,price_succ]
    unfold A at *
    have hcl := s.close
    simp only [div_eq_mul_inv] at hb hcl ⊢
    linarith only [ha,hb,hcl]

theorem stage (L : ℕ) [NeZero L] (hj : j ≤ N) : Stage d L U C N j := by
  induction j with
  | zero => exact h.initial L
  | succ j ih => exact h.advance hj (ih (by omega))

theorem final_error (L : ℕ) [NeZero L] :
    weight (1/4) (diag (after d L U N) - second d L U) ≤ 2383872*C^3/U^2 := by
  have hh := (h.stage L (le_refl N)).close
  have hc := h.one
  have hu := h.positive
  have h0 : 0 ≤ 3072*C/U * priceAt U C N :=
    mul_nonneg (by positivity) (h.price N).1
  apply ((le_add_of_nonneg_right h0).trans hh).trans_eq
  unfold diagonalBudget priceAt
  ring

theorem final_high (L : ℕ) [NeZero L] :
    weight (1/4) (high (after d L U N)) ≤ ((2:ℝ)/3)^N := by
  have hmono := weight_mono ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans (radius_ge (le_refl N)))
    (high (after d L U N))
  refine (hmono.trans (h.stage L (le_refl N)).small).trans ?_
  exact (mul_le_of_le_one_left (by positivity) (h.size.trans (by norm_num : (1:ℝ)/2 ≤ 1))).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

end Room

end BeforeCut

end FixedU
