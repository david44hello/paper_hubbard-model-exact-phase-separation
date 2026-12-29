-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SpectralInverse
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open NormedSpace
namespace AdSeries
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B]

def left (a : B) := ContinuousLinearMap.mul ℂ B a
def right (a : B) := (ContinuousLinearMap.mul ℂ B).flip a
def ad (a : B) := left a + right (-a)

lemma ad_apply (a b : B) : ad a b = a*b - b*a := by
  change a*b+b*(-a) = _
  rw [mul_neg,sub_eq_add_neg]

lemma left_pow (a b : B) (k : ℕ) : (left a ^ k) b = a^k * b := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih]
    exact (mul_assoc _ _ _).symm

lemma right_pow (a b : B) (k : ℕ) : (right a ^ k) b = b*a^k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ a,mul_apply_eq_comp,ih]
    exact mul_assoc _ _ _

variable [CompleteSpace B]

lemma exponential (A : B →L[ℂ] B) (b : B) :
    HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ • ((A^k) b)) (exp A b) := by
  let ev : (B →L[ℂ] B) →L[ℂ] B := ContinuousLinearMap.apply ℂ B b
  have hs : HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ • (A ^ k)) (exp A) :=
    exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hh := ev.hasSum hs
  have he (T : B →L[ℂ] B) : ev T = T b := rfl
  simp only [he] at hh
  exact hh

lemma exp_left (a b : B) : exp (left a) b = exp a * b := by
  have h := exponential (left a) b
  simp_rw [left_pow] at h
  refine h.unique ?_
  simpa only [smul_mul_assoc] using (exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_right b

lemma exp_right (a b : B) : exp (right a) b = b * exp a := by
  have h := exponential (right a) b
  simp_rw [right_pow] at h
  refine h.unique ?_
  simpa only [mul_smul_comm] using (exp_series_hasSum_exp' (𝕂 := ℂ) a).mul_left b

/-- The Baker–Campbell–Hausdorff conjugation series in any complex
Banach algebra. No smallness is needed for this identity. -/
theorem conjugate (a b : B) :
    HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ • ((ad a ^ k) b)) (exp a * b * exp (-a)) := by
  let +nondep : NormedAlgebra ℚ (B →L[ℂ] B) := .restrictScalars ℚ ℂ _
  have hcomm : Commute (left a) (right (-a)) := by
    apply ContinuousLinearMap.ext
    intro t
    exact (mul_assoc a t (-a)).symm
  have h := exponential (ad a) b
  rw [ad,exp_add_of_commute hcomm,mul_apply_eq_comp,exp_left,exp_right,← mul_assoc] at h
  exact h

end AdSeries

end FixedU
