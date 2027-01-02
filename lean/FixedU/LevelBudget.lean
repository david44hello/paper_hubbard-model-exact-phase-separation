-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BlockBudget
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Budget
variable {d : Dim} {L q : ℕ} [NeZero L] {J b C₀ ε : ℝ} {Z : Perturbation d}

lemma full_slope {α : ℝ → ℝ} {A : ℝ}
    (h : ∀ u r, LocalSlope α u r A) (u w : ℝ) : WindowSlope α u w A :=
  fun v z _ _ => h z |v-z| v le_rfl

lemma zero_slope {α : ℝ → ℝ} {u w : ℝ} (h : LocalSlope α u w 0) :
    WindowSlope α u w 0 := by
  intro v z hv hz
  have he (x : ℝ) (hx : |x-u| ≤ w) : α x = α u := by
    have h1 := h x hx
    rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at h1
    exact h1
  rw [he v hv,he z hz,sub_self,abs_zero,zero_mul]

theorem block_price (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hd : q ∣ L) (h2 : 2*q ≤ L) (hs : 1 ≤ width d J q)
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8*24 ≤ rhoStarConst d * width d J q)
    (hsm : Small d J C₀ ε q Z.range) (X : SetOfSites d L)
    {j : ℕ} (hk : blockSide q j ∣ L) {a : V d L} (ha : a ∈ corners d L (blockSide q j)) :
    let D := symGrid d L q hd h2
    let s := width d J q
    zStep Z D J b X (.block j a) ≤
      if 1/2 ≤ D.blockOcc J j a X then
        Scale.rate (4*slopeFactor d) s (b/8) j * Scale.length s j ^ d.toNat else 0 := by
  intro D s
  let R := polaronR d (4/J)
  let ρ := rhoStarConst d
  let ℓ := Scale.length s j
  let χ := blockCutoff d L q (blockSide q j) a
  let u := fun Y => blockCount χ Y / (ρ * ℓ ^ d.toNat)
  have hu : D.blockOcc J j a = u := by
    funext Y
    unfold Grid.blockOcc D
    rw [symGrid_blockChi hd h2 hk ha, width_blockSide]
  have hρ : 0 < ρ := Sec1.rhoStarConst_pos d
  have hR : 0 < R := polaronR_pos d (by positivity)
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hℓ : 0 < ℓ := Scale.length_pos hs' _
  have hℓR : ℓ * R = (blockSide q j:ℝ) := by
    unfold ℓ s
    rw [← width_blockSide]
    exact div_mul_cancel₀ _ hR.ne'
  change 4 * R ^ 2 * totalPrice Z X (fun Y => blockAngle b j (D.blockOcc J j a Y)) ≤ _
  rw [hu]
  let w := 16 / (s*(ρ*ℓ^d.toNat))
  by_cases hlo : 1/2 ≤ u X
  · rw [ite_eq_left hlo]
    have hg : 0 < b/8 := by positivity
    have hst : 0 ≤ Scale.steepness (b/8) j := by
      have := Scale.gap_pos hg j
      unfold Scale.steepness
      positivity
    have hprice := slope_bound hA hL ht hj hc he (dvd_blockSide q j) hk a X hsm hℓ hℓR
      hst (full_slope (blockAngle_localSlope hb j) _ _)
    refine hprice.trans ?_
    apply (div_le_iff₀ (pow_pos hℓ d.toNat)).mp
    refine le_trans (le_of_eq ?_) (Scale.window_rate (HubbardCoexistence.Phys.dim_two_le d)
      (mul_pos (by norm_num) (slopeFactor_pos d)).le hs hg j)
    unfold Scale.steepness
    rw [Nat.mul_comm 2 d.toNat,pow_mul]
    ring
  · rw [ite_eq_right hlo]
    have hm := Scale.length_ge hs j
    have hlen : 1 ≤ ℓ^d.toNat := one_le_pow₀ (hs.trans hm)
    have hw : w ≤ 1/4 := by
      unfold w
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hn := mul_le_mul_of_nonneg_left hlen (mul_pos hρ hs').le
      change 8*24 ≤ ρ*s at hsize
      linarith
    have hl : WindowSlope (blockAngle b j) (u X) w 0 := by
      apply zero_slope
      apply blockAngle_localSlope_zero_low hb
      have hbound := outerMargin_le_two_mul hb.le j
      linarith
    have hprice := slope_bound hA hL ht hj hc he (dvd_blockSide q j) hk a X hsm hℓ hℓR
      le_rfl hl
    simpa only [ne_eq, OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div] using hprice

lemma fine_price (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hd : q ∣ L) (h2 : 2*q ≤ L) (hs : 1 ≤ width d J q)
    (hsm : Small d J C₀ ε q Z.range) (X : SetOfSites d L) (a : V d L)
    {α : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B) (h : ∀ u r, LocalSlope α u r B) :
    4 * polaronR d (4/J)^2 * totalPrice Z X
      (fun Y => α ((symGrid d L q hd h2).occ J a Y)) ≤
      slopeFactor d * B^2 / width d J q^2 := by
  let s := width d J q
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hp := zero_lt_one.trans_le hs
  have heq : s * polaronR d (4/J) = q := div_mul_cancel₀ _ hr.ne'
  have ht' := slope_bound hA hL ht hj hc he (dvd_refl q) hd a X hsm hp heq hb (full_slope h _ _)
  have hn : 1 ≤ s^d.toNat := one_le_pow₀ hs
  rw [funext (blockCutoff_self hd h2 a)] at ht'
  apply ht'.trans
  apply div_le_div_of_nonneg_left
  · exact mul_nonneg (slopeFactor_pos d).le (sq_nonneg _)
  · positivity
  · exact le_mul_of_one_le_right (sq_nonneg _) hn

lemma occ_price (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hd : q ∣ L) (h2 : 2*q ≤ L) (hs : 1 ≤ width d J q)
    (hsm : Small d J C₀ ε q Z.range) (X : SetOfSites d L) (a : V d L) (b : ℝ) :
    zStep Z (symGrid d L q hd h2) J b X (.occ a) ≤ occFactor d / width d J q^2 := by
  let s := width d J q
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hp := zero_lt_one.trans_le hs
  have heq : s * polaronR d (4/J) = q := div_mul_cancel₀ _ hr.ne'
  have h1 := cutoff_bound hA hL ht hj hc he (dvd_refl q) hd a X hp heq one_pos
    (by norm_num : (0:ℝ) ≤ 64) (full_slope occAngle_localSlope _ _)
  rw [funext (blockCutoff_self hd h2 a)] at h1
  simp only [div_one,one_pow,mul_one] at h1
  refine h1.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hsm.occ (sq_nonneg _)).trans_eq (by ring)
end Budget

end FixedU
