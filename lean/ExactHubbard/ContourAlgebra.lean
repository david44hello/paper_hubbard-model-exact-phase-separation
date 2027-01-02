-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Windows
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

lemma mismatch {f n z p w m γ u : ℝ} (hf : 0 ≤ f) (hn : 0 ≤ n)
    (hp : 0 ≤ p) (he : f+n = z) (hw : 0 ≤ w) (hw' : w ≤ 1/4)
    (hm : w+γ ≤ m)
    (hl : f*(1-w)-n*(w/6)-p ≤ z*u)
    (hu : z*u ≤ f*(2+w)+n*(w/6)+p)
    (h : u ∈ Set.Icc (m/6) (1-m) ∨ 2+m ≤ u ∨ u ≤ -(m/6)) :
    γ*z*z ≤ 36*(f*n) + 12*z*p := by
  have hz : 0 ≤ z := he ▸ add_nonneg hf hn
  have hwm := mul_le_mul_of_nonneg_right hm hz
  have h₁ : f*(1-w)-n*(w/6)-p ≥ -(w/6)*z - p := by
    rw [← he]
    linarith only [hf,mul_le_mul_of_nonneg_left hw' hf]
  have h₂ : f*(2+w)+n*(w/6)+p ≤ (2+w)*z + p := by
    rw [← he]; linarith only [hn,mul_nonneg hn hw]
  have hab : γ*z ≤ 18*f + 6*p ∧ γ*z ≤ 18*n + 6*p := by
    rcases h with ⟨hl',hu'⟩|h|h
    · have h₃ : f*(2+w)+n*(w/6)+p ≤ (w/6)*z + 3*f + p := by
        rw [← he]
        linarith only [hf,mul_le_mul_of_nonneg_left hw' hf]
      have h₄ : (1-w)*z - n - p ≤ f*(1-w)-n*(w/6)-p := by
        rw [← he]
        linarith only [mul_nonneg hn hw]
      exact ⟨by linarith only [hu,h₃,hwm,mul_le_mul_of_nonneg_left hl' hz],
        by linarith only [hl,h₄,hwm,hn,hp,mul_le_mul_of_nonneg_left hu' hz]⟩
    · constructor <;> linarith only [hu,h₂,hwm,mul_le_mul_of_nonneg_left h hz,hf,hn,hp]
    · constructor <;> linarith only [hl,h₁,hwm,mul_le_mul_of_nonneg_left h hz,hf,hn,hp]
  have ha := mul_le_mul_of_nonneg_right hab.1 hn
  have hb := mul_le_mul_of_nonneg_right hab.2 hf
  rw [← he] at ha hb ⊢
  linarith only [ha,hb,mul_nonneg hf hp,mul_nonneg hn hp]

def contourRate (d : Dim) := 1 / (36 * 3^d.toNat + 12 : ℝ)

lemma rate_pos (d : Dim) : 0 < contourRate d := by unfold contourRate; positivity

lemma rate_le (d : Dim) : contourRate d ≤ 1 := by
  unfold contourRate
  exact div_le_one_of_le₀ (by linarith [show (0:ℝ) ≤ 3^d.toNat by positivity]) (by positivity)

lemma area_estimate (d : Dim) {γ f n p m : ℝ} (hm : 1 ≤ m) (hp : 0 ≤ p)
    (he : γ * m^d.toNat * m^d.toNat ≤ 36 * (f*n) + 12 * m^d.toNat * p)
    (hi : f*n ≤ 3^d.toNat * m^(d.toNat+1) * p) :
    contourRate d * γ * m^(d.toNat-1) ≤ p := by
  have hm' := zero_lt_one.trans_le hm
  have h : m ^ d.toNat * p ≤ m ^ (d.toNat+1) * p := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hm (Nat.le_succ d.toNat)) hp
  have hh : γ * m^d.toNat * m^d.toNat ≤
      (36 * (3:ℝ)^d.toNat + 12)*m^(d.toNat+1)*p := by linarith only [he,hi,h]
  have heq : m^d.toNat * m^d.toNat = m^(d.toNat-1) * m^(d.toNat+1) := by
    rw [← pow_add,← pow_add,show d.toNat + d.toNat = d.toNat-1 + (d.toNat+1) by cases d <;> decide]
  rw [mul_assoc,heq] at hh
  have hb : γ * m^(d.toNat-1) ≤ (36 * (3:ℝ)^d.toNat + 12)*p := by
    apply le_of_mul_le_mul_right _ (pow_pos hm' (d.toNat+1))
    linarith only [hh]
  rw [contourRate,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hb]

end ExactHubbard.Layout
