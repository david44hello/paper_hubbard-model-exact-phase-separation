-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WeightSeries
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open NormedSpace HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {U κ κ' : ℝ} {A : Family d L}

def rotate (U : ℝ) (A : Family d L) : Family d L := familySum (stepTerm U A)

lemma SupportedFamily.term (ha : SupportedFamily A) (U : ℝ) (k : ℕ) :
    SupportedFamily (stepTerm U A k) :=
  (((ha.generate U).power ha k).scale _).difference (((ha.generate U).power ha.off k).scale _)

lemma rotation_sums (ha : SupportedFamily A) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hr : stepRate κ κ' U A ≤ 1/2) : SumsTo (stepTerm U A) (rotate U A) := by
  have hs := summable_geometric_of_lt_one (step_nonneg hκ U A)
    (hr.trans_lt (by norm_num : (1:ℝ)/2 < 1))
  exact series_of_bound hκ' (fun i => (ha.term U i).locality.zero)
    (hs.mul_right (3 * weight κ A)) (step_coefficient hκ' hκ U A)

lemma rotation_supported (ha : SupportedFamily A) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hr : stepRate κ κ' U A ≤ 1/2) : SupportedFamily (rotate U A) :=
  SupportedFamily.hasSum (ha.term U) (rotation_sums ha hκ' hκ hr)

theorem rotation_identity (hu : 0 < U) (ha : SupportedFamily A)
    (hκ' : 0 ≤ κ') (hκ : κ' < κ) (hr : stepRate κ κ' U A ≤ 1/2) :
    exp (clTotal (generator U A)) * (penalty d L U + clTotal A) *
        exp (-clTotal (generator U A)) = penalty d L U + clTotal (rotate U A) := by
  have h := (step_series hu ha).unique (rotation_sums ha hκ' hκ hr).total
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

lemma tail_bound (ha : SupportedFamily A) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hr : stepRate κ κ' U A ≤ 1/2) (j : ℕ) :
    weight κ' (rotate U A - ∑ i ∈ Finset.range j, stepTerm U A i) ≤
      (stepRate κ κ' U A)^j * (6 * weight κ A) := by
  let q := stepRate κ κ' U A
  have hq : 0 ≤ q := step_nonneg hκ U A
  have hq' : q < 1 := hr.trans_lt (by norm_num)
  have hs := (hasSum_geometric_of_lt_one hq hq').mul_right (q^j * (3 * weight κ A))
  have hlim := (rotation_sums ha hκ' hκ hr).drop j
  refine (hlim.bound (κ := κ') hs (fun i => (step_coefficient hκ' hκ U A (i+j)).trans_eq
    (by rw [pow_add,mul_assoc]))).trans ?_
  have h2 : (1-q)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (sub_pos.mpr hq')).mpr (by
    change q ≤ 1/2 at hr
    linarith)
  have hw := weight_nn κ A
  exact (mul_le_mul_of_nonneg_right h2 (show 0 ≤ q^j * (3*weight κ A) by positivity)).trans_eq
    (by unfold q; ring)

lemma step_constant (U : ℝ) (A : Family d L) : stepTerm U A 0 = diag A := by
  rw [stepTerm,corr_zero,high]
  abel

theorem step_small (ha : SupportedFamily A) (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hr : stepRate κ κ' U A ≤ 1/2) :
    weight κ' (rotate U A - diag A) ≤ stepRate κ κ' U A * (6 * weight κ A) := by
  simpa only [Finset.sum_range_one,step_constant,pow_one] using tail_bound ha hκ' hκ hr 1

theorem first_remainder (h : stepRate 2 1 U (hops : Family d L) ≤ 1/2) :
    weight 1 (diag (rotate U (hops : Family d L)) - second d L U) ≤
      (stepRate 2 1 U (hops : Family d L))^2 * (6 * weight 2 (hops : Family d L)) := by
  rw [← first_two,← map_sub]
  apply (diag_bound _ _).trans
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using
    tail_bound (hop_family d L) zero_le_one (by norm_num : (1:ℝ) < 2) h 2

end BeforeCut

end FixedU
