-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ProbeLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys NormedSpace
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Family d L} {U κ κ' : ℝ}

def probeTerm (A B : Family d L) (k : ℕ) :=
  (k.factorial:ℂ)⁻¹ • adPower A B k

def probeImage (A B : Family d L) := familySum (probeTerm A B)

lemma probe_sums (ha : Local A) (hb : Local B) (h0 : 0 ≤ κ') (hk : κ' < κ)
    (hr : 16 * weight κ A / (κ - κ') ≤ 1/2) :
    SumsTo (probeTerm A B) (probeImage A B) := by
  have hq : 0 ≤ 16 * weight κ A / (κ-κ') :=
    div_nonneg (mul_nonneg (by norm_num) (weight_nn _ _)) (sub_nonneg.mpr hk.le)
  have hs := summable_geometric_of_lt_one hq (hr.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  exact series_of_bound h0 (fun k => ((ha.power hb k).scale ((k.factorial:ℂ)⁻¹)).zero)
    (hs.mul_right (weight κ B)) (weight_inv_factorial_smul_adPower_le A B h0 hk)

lemma move_change (ha : Local A) (hb : Local B) (h0 : 0 ≤ κ') (hk : κ' < κ)
    (hr : 16 * weight κ A / (κ - κ') ≤ 1/2) :
    weight κ' (probeImage A B - B) ≤ 32 * weight κ A / (κ-κ') * weight κ B := by
  let q := 16 * weight κ A / (κ-κ')
  have hq : 0 ≤ q :=
    div_nonneg (mul_nonneg (by norm_num) (weight_nn _ _)) (sub_nonneg.mpr hk.le)
  have hs := (hasSum_geometric_of_lt_one hq (hr.trans_lt (by norm_num : (1:ℝ)/2 < 1))).mul_right
    (q * weight κ B)
  have hd := (probe_sums ha hb h0 hk hr).drop 1
  have he : probeTerm A B 0 = B := by simp [probeTerm]
  rw [Finset.sum_range_one,he] at hd
  refine (hd.bound (κ := κ') hs (fun i => (weight_inv_factorial_smul_adPower_le A B h0 hk
    (i+1)).trans_eq (by rw [pow_succ,mul_assoc]))).trans ?_
  have h2 : (1-q)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (by unfold q;linarith)).mpr
    (by unfold q; linarith)
  exact (mul_le_mul_of_nonneg_right h2 (mul_nonneg hq (weight_nn κ B))).trans_eq
    (by unfold q; ring)

lemma move_local (ha : Local A) (hb : Local B) (h0 : 0 ≤ κ') (hk : κ' < κ)
    (hr : 16 * weight κ A / (κ - κ') ≤ 1/2) :
    Local (probeImage A B) :=
  (probe_sums ha hb h0 hk hr).locality (fun k => (ha.power hb k).scale ((k.factorial:ℂ)⁻¹))

lemma move_symm (ha : Local A) (hb : Local B) (h0 : 0 ≤ κ') (hk : κ' < κ)
    (hr : 16 * weight κ A / (κ - κ') ≤ 1/2)
    (hA : ∀ S, LinearMap.adjoint (A S) = -(A S)) (hB : Hermitian B) :
    Hermitian (probeImage A B) := by
  apply (probe_sums ha hb h0 hk hr).hermitian
  intro k
  have h := (Hermitian.power hA hB k).real (k.factorial:ℝ)⁻¹
  push_cast at h
  exact h

lemma move_trans (ha : Local A) (hb : Local B) (h0 : 0 ≤ κ') (hk : κ' < κ)
    (hr : 16 * weight κ A / (κ - κ') ≤ 1/2)
    (hA : Covariant A) (hB : Covariant B) :
    Covariant (probeImage A B) :=
  (probe_sums ha hb h0 hk hr).covariant (fun k => (hA.power hB k).scale ((k.factorial:ℂ)⁻¹))

lemma power_local_formula (ha : SupportedFamily A) (hb : Local B) (k : ℕ) :
    clTotal (adPower A B k) = (AdSeries.ad (clTotal A) ^ k) (clTotal B) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := total_bracket (A := A) (B := adPower A B k) (fun S => (ha S).1)
      (fun S => (ha.locality.power hb k S).2.1)
    rw [adPower,pow_succ',mul_apply_eq_comp,← ih,AdSeries.ad_apply]
    unfold clTotal
    rw [ht,map_sub,toCLM_mul,toCLM_mul]

theorem move_action (ha : SupportedFamily A) (hb : Local B) (h0 : 0 ≤ κ') (hk : κ' < κ)
    (hr : 16 * weight κ A / (κ - κ') ≤ 1/2) :
    clTotal (probeImage A B) * exp (clTotal A) = exp (clTotal A) * clTotal B := by
  have hs := (probe_sums ha.locality hb h0 hk hr).total
  have he (k : ℕ) : clTotal (probeTerm A B k) =
      (k.factorial:ℂ)⁻¹ • ((AdSeries.ad (clTotal A) ^ k) (clTotal B)) := by
    rw [← power_local_formula ha hb]
    simp only [probeTerm,clTotal,total,Pi.smul_apply,← Finset.smul_sum,map_smul]
  simp_rw [he] at hs
  let : CompleteSpace (Vec d L →L[ℂ] Vec d L) := clm_complete (Vec d L)
  let +nondep : NormedAlgebra ℚ (Vec d L →L[ℂ] Vec d L) := .restrictScalars ℚ ℂ _
  rw [hs.unique (AdSeries.conjugate _ _),mul_assoc (_ * _),
    ← exp_add_of_commute (Commute.refl (clTotal A)).neg_left,neg_add_cancel,exp_zero,mul_one]

end BeforeCut

end FixedU
