-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ZBound
public import FixedU.Tree
public import FixedU.Motion
public import FixedU.BlockPrice
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open Blocks HubbardCoexistence.Phys

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J ε C₀ : ℝ}

theorem term_range (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (S : SetOfSites d L) (hn : Z.term S ≠ 0) :
    Perturbation.Supported (d := d) Z.range S := by
  have h := (hA.2.2 L hL ht).1 S
  by_cases hz : Z.first S = 0
  · exact h.2.2.2.1 (by simpa [Perturbation.term,hz] using hn)
  obtain ⟨hs,hc⟩ := h.2.2.1 hz
  exact ⟨hs.trans (min_le_right _ _),hc⟩

def momentFactor (d : Dim) (C₀ ε : ℝ) := 81 * shortFactor d C₀ + ε

theorem moment_four (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then (S.card : ℝ)^4 * onorm (d := d) (Z.term S) else 0) ≤
      momentFactor d C₀ ε * J := by
  have hf := short_moment hA hL ht hj hc x
  have hg := (hA.2.2 L hL ht).2 x
  have hb := add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 81)) hg
  rw [Finset.mul_sum,← Finset.sum_add_distrib] at hb
  unfold momentFactor
  rw [add_mul, mul_assoc]
  refine le_trans ?_ hb
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · have hu : onorm (d := d) (Z.term S) ≤ onorm (d := d) (Z.first S) + onorm (d := d) (Z.rest S) := by
      unfold Perturbation.term onorm
      rw [map_add]
      exact norm_add_le _ _
    refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
    rw [mul_add]
    apply add_le_add _ le_rfl
    by_cases hz : Z.first S = 0
    · simp [hz,onorm]
    have hs : S.card ≤ 3 := (((hA.2.2 L hL ht).1 S).2.2.1 hz).1.trans (min_le_left _ _)
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hle : (S.card : ℝ) ≤ 3 := by exact_mod_cast hs
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 4).trans (by norm_num)
  · simp

def WindowSlope (α : ℝ → ℝ) (u w A : ℝ) : Prop :=
  ∀ v z : ℝ, |v-u| ≤ w → |z-u| ≤ w → |α v - α z| ≤ A * |v-z|

/-- A cutoff oscillation estimate intrinsic to one connected set.
The constant t absorbs the density normalization when reading a block. -/
def CutoffGradient (d : Dim) {L : ℕ} [NeZero L] (χ : V d L → ℝ) (r : ℕ) (t : ℝ) : Prop :=
  ∀ S : SetOfSites d L, Perturbation.Supported (d := d) r S →
  ∀ x ∈ S, ∀ y ∈ S, |χ x ^ 2 - χ y ^ 2| ≤ t * S.card

lemma osc_nonneg (S : SetOfSites d L) (β : SetOfSites d L → ℝ) (X : SetOfSites d L) :
    0 ≤ oscillation (d := d) S β X :=
  (abs_nonneg _).trans (le_osc (key := holeKey (d := d) S) (β := β) (i := X) rfl rfl)

lemma move_oscillation {χ : V d L → ℝ} {t A : ℝ} {r : ℕ} (ht : 0 ≤ t) (ha : 0 ≤ A)
    {S : SetOfSites d L} (hs : Perturbation.Supported (d := d) r S)
    (hg : CutoffGradient d χ r t)
    {X : SetOfSites d L} {α : ℝ → ℝ}
    (hl : WindowSlope α (blockCount χ X) (t * (r:ℝ)^2) A) :
    |oscillation (d := d) S (α ∘ blockCount χ) X| ≤ A * t * (S.card:ℝ)^2 := by
  rw [abs_of_nonneg (osc_nonneg S _ X)]
  refine osc_le (by positivity) ?_
  intro Y W hy hw
  have change_count : ∀ Y W : SetOfSites d L, holeKey (d := d) S Y = holeKey (d := d) S W →
      |blockCount χ Y - blockCount χ W| ≤ t * (S.card:ℝ)^2 := by
    intro Y W h
    obtain ⟨h1,h2⟩ := (same_key (d := d) S Y W).mp h
    exact many_move_count χ Y W S t ht h1 h2 (hg S hs)
  have hcard := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg S.card) (Nat.cast_le.mpr hs.1 : (S.card:ℝ) ≤ r) 2) ht
  have h := hl _ _ ((change_count _ _ hy).trans hcard) ((change_count _ _ hw).trans hcard)
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (change_count _ _ (hy.trans hw.symm)) ha)

lemma off_support (χ : V d L → ℝ) (α : ℝ → ℝ) (X S : SetOfSites d L)
    (hs : ∀ x ∈ S, χ x = 0) :
    oscillation (d := d) S (α ∘ blockCount χ) X = 0 := by
  refine le_antisymm (osc_le le_rfl ?_) (osc_nonneg _ _ _)
  intro Y W hy hw
  have he := ((same_key (d := d) S Y W).mp (hy.trans hw.symm)).1
  have h (T : SetOfSites d L) : blockCount χ (T \ S) = blockCount χ T := by
    unfold blockCount
    apply Finset.sum_subset Finset.sdiff_subset
    intro x hx hnot
    have hm : x ∈ S := by by_contra hn; exact hnot (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
    simp [hs x hm]
  simp only [Function.comp_apply,← h Y,← h W,he,sub_self,abs_zero,le_refl]

end FixedU
