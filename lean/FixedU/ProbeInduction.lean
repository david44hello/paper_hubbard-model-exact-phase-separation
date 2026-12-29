-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ProbeRates
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys NormedSpace
namespace BeforeCut
variable {d : Dim} {L N j : ℕ} [NeZero L] {U C : ℝ} {W : Family d L}

def shifted (U : ℝ) (W : Family d L) : ℕ → Family d L
  | 0 => W
  | j+1 => probeImage (genAt d L U j) (shifted U W j)

structure ProbeStage (U C : ℝ) (N : ℕ) (W : Family d L) (j : ℕ) : Prop where
  loc : Local (shifted U W j)
  symm : Hermitian (shifted U W j)
  trans : Covariant W → Covariant (shifted U W j)
  bulk : weight (probeLevel N j) (shifted U W j) + shrink j * weight 2 W ≤ 2 * weight 2 W
  drift : weight (1/8) (shifted U W j - W) + 6144*C/U * shrink j * weight 2 W ≤
    6144*C/U * weight 2 W

lemma zero_weight (κ : ℝ) (d : Dim) (L : ℕ) [NeZero L] :
    weight κ (0 : Family d L) = 0 := by
  refine le_antisymm (Finset.sup'_le _ _ fun x _ => ?_) (weight_nn _ _)
  simp [onorm]

lemma probe_initial (U C : ℝ) (N : ℕ) (hw : Local W) (hs : Hermitian W) :
    ProbeStage U C N W 0 := by
  refine ⟨hw,hs,fun h => h,?_,?_⟩
  · rw [shifted,shrink,pow_zero,one_mul,two_mul]
    exact add_le_add (weight_mono (by simp [probeLevel]; norm_num) _) le_rfl
  · rw [shifted,sub_self,zero_weight,zero_add,shrink,pow_zero,mul_one]

namespace Room
variable (h : Room d U C N)
include h

lemma gen_supported (L : ℕ) [NeZero L] (hj : j ≤ N) :
    SupportedFamily (genAt d L U j) :=
  (h.regular_input L (hj.trans (Nat.le_succ _))).support.generate _

lemma probe_small (L : ℕ) [NeZero L] (hj : j ≤ N) :
    0 ≤ probeLevel N (j+1) ∧ probeLevel N (j+1) < probeLevel N j ∧
      16 * weight (probeLevel N j) (genAt d L U j) /
        (probeLevel N j - probeLevel N (j+1)) ≤ 1/2 := by
  have hh := h.ratio_strong L hj
  refine ⟨(by norm_num : (0:ℝ) ≤ 1/4).trans (level_lower (Nat.succ_le_succ hj)),
    sub_pos.mp (by rw [level_gap];positivity),?_⟩
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,shrink_le j]

lemma probe_next (hj : j ≤ N) (p : ProbeStage U C N W j) : ProbeStage U C N W (j+1) := by
  have hr := h.regular_input L (hj.trans (Nat.le_succ _))
  have hl := (h.gen_supported L hj).locality
  obtain ⟨h0,hk,hq⟩ := h.probe_small L hj
  have hnn := weight_nn 2 W
  have hprev := p.bulk
  have hb : weight (probeLevel N j) (shifted U W j) ≤ 2 * weight 2 W :=
    (le_add_of_nonneg_right (mul_nonneg (shrink_nn _) hnn)).trans p.bulk
  have hn := weight_nn (probeLevel N j) (shifted U W j)
  refine ⟨move_local hl p.loc h0 hk hq,move_symm hl p.loc h0 hk hq
    (generator_skew hr.symm) p.symm,fun hW => move_trans hl p.loc h0 hk hq
    (generator_covariant hr.trans _) (p.trans hW),?_,?_⟩
  · have ht := (move_change hl p.loc h0 hk hq).trans
      (mul_le_mul (h.ratio_strong L hj) hb hn (mul_nonneg (by norm_num) (shrink_nn _)))
    have hx := weight_add (probeLevel N (j+1)) (shifted U W (j+1) - shifted U W j) (shifted U W j)
    rw [sub_add_cancel] at hx
    rw [shrink_step]
    rw [← shifted] at ht
    linarith only [ht,hx,hprev,weight_mono hk.le (shifted U W j),mul_nonneg (shrink_nn j) hnn]
  · have hweak : 1/8 < probeLevel N j := lt_of_lt_of_le (by norm_num)
      (level_lower (hj.trans (Nat.le_succ _)))
    obtain ⟨hweak1,hweak2⟩ := h.ratio_weak L hj
    have hq' : 16 * weight (probeLevel N j) (genAt d L U j) / (probeLevel N j-1/8) ≤ 1/2 := by
      simp only [div_eq_mul_inv] at hweak1 hweak2 ⊢
      linarith only [hweak1,hweak2]
    have hpos := h.positive
    have hc := h.one
    have ht := (move_change hl p.loc (by norm_num) hweak hq').trans
      (mul_le_mul hweak1 hb hn (mul_nonneg (by positivity) (shrink_nn _)))
    have hx := weight_add (1/8) (shifted U W (j+1) - shifted U W j) (shifted U W j - W)
    rw [sub_add_sub_cancel] at hx
    rw [← shifted] at ht
    rw [shrink_step]
    have hu := p.drift
    simp only [div_eq_mul_inv] at ht hx hu ⊢
    linarith only [ht,hx,hu]

lemma probes (hw : Local W) (hs : Hermitian W) (hj : j ≤ N+1) : ProbeStage U C N W j := by
  induction j with
  | zero => exact probe_initial U C N hw hs
  | succ j ih => exact h.probe_next (by omega) (ih (by omega))

end Room
end BeforeCut

end FixedU
