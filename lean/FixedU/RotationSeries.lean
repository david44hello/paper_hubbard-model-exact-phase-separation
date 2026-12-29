-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LiePower
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open NormedSpace
namespace AdSeries
variable {B : Type} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

lemma shifted (a b : B) :
    HasSum (fun k : ℕ => ((k+1).factorial:ℂ)⁻¹ • ((ad a ^ k) (ad a b)))
      (exp a * b * exp (-a) - b) := by
  have h := (hasSum_nat_add_iff' 1).mpr (conjugate a b)
  simpa only [Finset.sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,
    pow_zero,one_apply_eq_self,pow_succ,mul_apply_eq_comp] using h

theorem correction (a H B₀ V : B) (h : ad a H = -V) :
    HasSum (fun k : ℕ => (k.factorial:ℂ)⁻¹ • ((ad a ^ k) B₀) -
      ((k+1).factorial:ℂ)⁻¹ • ((ad a ^ k) V))
      (exp a * (H+B₀) * exp (-a) - H) := by
  have hh := shifted a H
  simp only [h,map_neg,smul_neg] at hh
  have hc := (conjugate a B₀).add hh
  simp only [mul_add,add_mul,sub_eq_add_neg] at hc ⊢
  rwa [show exp a * H * exp (-a) + exp a * B₀ * exp (-a) + -H =
    exp a * B₀ * exp (-a) + (exp a * H * exp (-a) + -H) by abel]

end AdSeries

namespace BeforeCut

variable {d : Dim} {L : ℕ} [NeZero L] {A B V₀ : Family d L}

def corrTerm (A B V₀ : Family d L) (k : ℕ) :=
  (k.factorial:ℂ)⁻¹ • adPower A B k -
    ((k+1).factorial:ℂ)⁻¹ • adPower A V₀ k

lemma corr_zero (A B V₀ : Family d L) : corrTerm A B V₀ 0 = B-V₀ := by
  simp [corrTerm,adPower]

lemma corr_one (A B V₀ : Family d L) :
    corrTerm A B V₀ 1 = bracket A B - (2:ℂ)⁻¹ • bracket A V₀ := by
  norm_num [corrTerm,adPower,Nat.factorial]

theorem corrected_series (ha : SupportedFamily A) (hb : SupportedFamily B)
    (hv : SupportedFamily V₀) (H : Vec d L →L[ℂ] Vec d L)
    (h : AdSeries.ad (clTotal A) H = -clTotal V₀) :
    HasSum (fun k : ℕ => clTotal (corrTerm A B V₀ k))
      (exp (clTotal A) * (H+clTotal B) * exp (-clTotal A) - H) := by
  have he (k : ℕ) : clTotal (corrTerm A B V₀ k) =
      (k.factorial:ℂ)⁻¹ • ((AdSeries.ad (clTotal A) ^ k) (clTotal B)) -
        ((k+1).factorial:ℂ)⁻¹ • ((AdSeries.ad (clTotal A) ^ k) (clTotal V₀)) := by
    rw [← power_formula ha hb,← power_formula ha hv]
    simp only [corrTerm,clTotal,total,Pi.sub_apply,Pi.smul_apply,Finset.sum_sub_distrib,
      ← Finset.smul_sum,map_smul,map_sub]
  simp_rw [he]
  let : CompleteSpace (Vec d L →L[ℂ] Vec d L) := clm_complete (Vec d L)
  exact AdSeries.correction (clTotal A) H (clTotal B) (clTotal V₀) h

end BeforeCut

end FixedU
