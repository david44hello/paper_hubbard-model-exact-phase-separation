-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ProbeStep
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {N j : ℕ} {U C : ℝ}

def probeLevel (N j : ℕ) := 1/2 - (j:ℝ)/(4*((N:ℝ)+1))

def shrink (j : ℕ) := ((2:ℝ)/3)^j

lemma shrink_nn (j : ℕ) : 0 ≤ shrink j := by unfold shrink; positivity

lemma shrink_le (j : ℕ) : shrink j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma shrink_step (j : ℕ) : shrink (j+1) = 2/3 * shrink j := pow_succ' _ _

lemma level_lower (hj : j ≤ N+1) : 1/4 ≤ probeLevel N j := by
  rw [probeLevel,le_sub_comm,div_le_iff₀ (by positivity)]
  have hc : (j:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hj
  linarith

lemma level_upper (hj : j ≤ N) : probeLevel N j ≤ expo N j :=
  (sub_le_self _ (by positivity)).trans (expo_floor hj)

lemma level_gap (N j : ℕ) :
    probeLevel N j - probeLevel N (j+1) = 1/(4*((N:ℝ)+1)) := by
  unfold probeLevel
  push_cast
  ring

namespace Room
variable (h : Room d U C N)
include h

theorem ratio_strong (L : ℕ) [NeZero L] (hj : j ≤ N) :
    let k := probeLevel N j
    let k' := probeLevel N (j+1)
    32 * weight k (genAt d L U j) / (k-k') ≤ (1/64) * shrink j := by
  intro k k'
  have hc := h.one
  have hu := h.positive
  have hg : weight k (genAt d L U j) ≤ 4*C/U * shrink j :=
    (weight_mono (level_upper hj) _).trans (h.genBound L hj)
  have hcap : 32768*C*((N:ℝ)+1) ≤ U := by
    refine le_trans ?_ h.large
    gcongr
    nlinarith
  have hh : k-k' = 1/(4*((N:ℝ)+1)) := level_gap N j
  rw [hh,one_div,div_inv_eq_mul]
  have h1 := mul_le_mul_of_nonneg_right hg (by positivity : (0:ℝ) ≤ 4*((N:ℝ)+1))
  have h2 := mul_le_mul_of_nonneg_right hcap (shrink_nn j)
  have h3 := mul_le_mul_of_nonneg_left h1 hu.le
  simp only [div_eq_mul_inv] at h3
  have h4 : U * (4*C*U⁻¹*shrink j*(4*((N:ℝ)+1))) =
      4*C*shrink j*(4*((N:ℝ)+1)) := by field_simp
  rw [h4] at h3
  apply le_of_mul_le_mul_left _ hu
  linarith only [h3,h2]

theorem ratio_weak (L : ℕ) [NeZero L] (hj : j ≤ N) :
    let k := probeLevel N j
    32 * weight k (genAt d L U j) / (k-1/8) ≤ 1024*C/U * shrink j ∧
      1024*C/U * shrink j ≤ 1 := by
  intro k
  have hc := h.one
  have hu := h.positive
  have hg : weight k (genAt d L U j) ≤ 4*C/U * shrink j :=
    (weight_mono (level_upper hj) _).trans (h.genBound L hj)
  have hs : 1/4 ≤ k := level_lower (hj.trans (Nat.le_succ _))
  refine ⟨?_,?_⟩
  · rw [div_le_iff₀ (by linarith : 0 < k-1/8)]
    have hh := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (by positivity : 0 ≤ 1024*C/U) (shrink_nn j))
    simp only [div_eq_mul_inv] at hg hh ⊢
    linarith only [hg,hh]
  · refine (mul_le_of_le_one_right (by positivity) (shrink_le j)).trans ?_
    rw [div_le_iff₀ hu]
    linarith only [hc,h.big]

end Room
end BeforeCut

end FixedU
