-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ChainZ
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

theorem test_side {R δ s t : ℝ} (r : ℕ) (hR : 0 < R) (hδ : δ ≤ 1/2)
    (hbig : 1 ≤ δ*R) (hs : 1 ≤ s) (ht : s * 4^r ≤ t) :
    ∃ q k : ℕ, 0 < q ∧ CorrectPeriod R δ q ∧ (q:ℝ) / R ∈ Set.Icc s (4*s+1) ∧
      ((blockSide q (k+r) : ℕ) : ℝ) / R ∈ Set.Icc t (2*t) := by
  have h1 : 0 < s := zero_lt_one.trans_le hs
  have hpow : 0 < (4:ℝ)^r := by positivity
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hbig' : 1 ≤ t / (s * 4^r) := (one_le_div (by positivity)).mpr ht
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near hbig' (by norm_num : (1:ℝ) < 4)
  let v := t / (4:ℝ)^(k+r)
  have hv : s ≤ v := by
    rw [show v = t / 4^(k+r) from rfl,le_div_iff₀ (by positivity),pow_add]
    linarith only [(le_div_iff₀ (by positivity : 0 < s * 4^r)).mp hk]
  have hv' : v < 4*s := by
    unfold v
    rw [div_lt_iff₀ (by positivity),pow_add]
    rw [pow_succ] at hk'
    linarith only [(div_lt_iff₀ (by positivity : 0 < s * 4^r)).mp hk']
  obtain ⟨q,hq,hp,hqv⟩ := choose_period hR hδ hbig (hs.trans hv)
  refine ⟨q,k,hq,hp,⟨hv.trans hqv.1, by linarith [hqv.2]⟩,?_⟩
  have hside : ((blockSide q (k+r) : ℕ):ℝ) / R = (q:ℝ) / R * 4^(k+r) := by
    unfold blockSide
    push_cast
    ring
  rw [hside]
  have eq : v * 4^(k+r) = t := div_mul_cancel₀ _ (by positivity)
  refine ⟨eq.symm.le.trans (mul_le_mul_of_nonneg_right hqv.1 (by positivity)),?_⟩
  have he : (q:ℝ) / R ≤ 2 * v := by linarith [hqv.2]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (4:ℝ)^(k+r))).trans_eq
    (by rw [mul_assoc,eq])

end FixedU
