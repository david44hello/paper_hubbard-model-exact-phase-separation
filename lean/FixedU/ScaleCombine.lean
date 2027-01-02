-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SpatialRates
public import FixedU.Seam
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Count
variable {d : Dim} {q k r : ℕ} {U J S b ε c : ℝ}

def coefficient (d : Dim) (s ε c : ℝ) (r : ℕ) :=
  factor d s r * 3^d.toNat / (ε*c)

lemma coefficient_pos (d : Dim) (hs : 0 < S) (he : 0 < ε) (hc : 0 < c) (r : ℕ) :
    0 < coefficient d S ε c r := by
  have := factor_pos d hs r
  unfold coefficient
  positivity

lemma amount_eq (d : Dim) (hJ : 0 < J) (hq : 0 < q) (k r : ℕ) (b ε c : ℝ) :
    amount d J b ε (readPayment d J c q) q k r =
    (polaronR d (4/J)^2 * polaronR d (4/J)^d.toNat) *
      (coefficient d (width d J q) ε c r * (Scale.length (width d J q) (k+r) / levelGap b k)) := by
  have hR := polaronR_pos d (show 0 < 4/J by positivity)
  have hs : 0 < width d J q := div_pos (Nat.cast_pos.mpr hq) hR
  have hv : (q:ℝ)^d.toNat =
      (width d J q)^(d.toNat-1) * width d J q * polaronR d (4/J)^d.toNat := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ d.toNat by cases d <;> decide),← mul_pow,
      width,div_mul_cancel₀ _ hR.ne']
  unfold amount readPayment cost coefficient Scale.length
  rw [hv]
  generalize width d J q = s at hs ⊢
  simp only [div_eq_mul_inv,mul_inv_rev]
  have hn := (pow_pos hs (d.toNat-1)).ne'
  field_simp

theorem uniform_amount (d : Dim) (hS : 1 ≤ S) (hb : 0 < b)
    (he : 0 < ε) (hc : 0 < c) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : ℝ, 0 < U → ∀ q : ℕ, 0 < q →
      let J := exchangeJ U
      width d J q ∈ Set.Icc 1 S → ∀ k : ℕ,
        amount d J b ε (readPayment d J c q) q k r *
          (2 * readError d J b q k + 5 * remainder U) ≤
        spatialError C U (width d J (blockSide q (k+r))) := by
  obtain ⟨C,hC,h⟩ := uniform_rate r (coefficient_pos d (zero_lt_one.trans_le hS) he hc r)
    (blockFactor_pos d) hS hb
  refine ⟨C,hC,?_⟩
  intro U hU q hq J hs k
  let s := width d J q
  let B := Scale.rate (blockFactor d) s (b/8) k
  let W := polaronR d (4/J)^2 * polaronR d (4/J)^d.toNat
  have hJ : 0 < J := div_pos (by norm_num) hU
  have hs0 := zero_lt_one.trans_le hs.1
  have heq : W = U/4 := by
    unfold W
    rw [show 4/J = U from exchange_of_inverse U]
    exact radius_identity d hU
  have hw : 0 < W := heq.symm ▸ (show 0 < U/4 by positivity)
  have hz : 0 < remainder U := Real.exp_pos _
  have hB : 0 < B := Scale.rate_pos (blockFactor_pos d) hs0 (by positivity) k
  have hl := Scale.length_pos hs0 (k+r)
  have hg := levelGap_pos hb k
  have hle : coefficient d s ε c r ≤ coefficient d S ε c r := by
    have hs' : s ≤ S := hs.2
    have hs'' : 0 < s := hs0
    unfold coefficient factor
    gcongr
  have h1 : W * (2 * readError d J b q k + 5 * remainder U) ≤
      B + 10 * (U * remainder U) := by
    have hread : readError d J b q k = B / (2*W) := by
      unfold readError W B s
      rw [mul_assoc]
    rw [hread,mul_add,← mul_assoc, mul_comm W (2:ℝ),mul_div_cancel₀ _ (by positivity : 2*W ≠ 0),
      heq]
    linarith only [mul_pos hU hz]
  rw [amount_eq d hJ hq,width_blockSide,mul_comm W, mul_assoc]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hle (div_nonneg hl.le hg.le)) h1 ?_ ?_).trans ?_
  · exact mul_nonneg hw.le (by rw [show readError d J b q k = B / (2*W) by
        unfold readError W B s; rw [mul_assoc]]; positivity)
  · exact mul_nonneg (coefficient_pos d (zero_lt_one.trans_le hS) he hc r).le (by positivity)
  apply (h s hs k (U * remainder U) (by positivity)).trans
  unfold spatialError
  rw [← mul_assoc (Scale.length s (k+r) ^ 2)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC.le

end Count

end FixedU
