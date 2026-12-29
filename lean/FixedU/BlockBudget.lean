-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Budget
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Budget
variable {d : Dim} {L q m : ℕ} [NeZero L] {J b : ℝ}

lemma support_card (hq : q ∣ m) (hm : m ∣ L) (a : V d L) :
    ∃ H : SetOfSites d L, (∀ x ∉ H, blockCutoff d L q m a x = 0) ∧
      (H.card : ℝ) ≤ 2^d.toNat * (m:ℝ)^d.toNat := by
  have hq0 := pos_of_dvd_torus (hq.trans hm)
  have hm0 := pos_of_dvd_torus hm
  have hqm := Nat.le_of_dvd hm0 hq
  by_cases hbig : L ≤ 2*m
  · refine ⟨Finset.univ,by simp,?_⟩
    have hN : Fintype.card (V d L) = L^d.toNat := by simp [V,Site]
    rw [Finset.card_univ,hN,← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left hbig d.toNat
  let H := Fintype.piFinset fun i : Fin d.toNat => supp1D L m (q/4) (a i)
  refine ⟨H,?_,?_⟩
  · intro x hx
    by_contra hn
    apply hx
    unfold H
    rw [Fintype.mem_piFinset]
    intro i
    have hi := Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun h0 => hi ?_⟩
    rw [blockCutoff1D,ite_eq_right (by omega : ¬ L ≤ m),h0,trigRamp_zero]
  · unfold H
    rw [Fintype.card_piFinset]
    have he (i : Fin d.toNat) : (supp1D L m (q/4) (a i)).card = m + 2*(q/4) :=
      card_supp1D (by omega) (by omega) _
    simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left (by omega : m + 2*(q/4) ≤ 2*m) d.toNat

lemma lipschitz_sq (hq : q ∣ m) (hm : m ∣ L) (a x y : V d L)
    (h : (torusGraph d.toNat L).Adj x y) :
    |blockCutoff d L q m a x ^ 2 - blockCutoff d L q m a y ^ 2| ≤ 16 / (q:ℝ) := by
  obtain ⟨hx,hx'⟩ := blockCutoff_mem_Icc hq hm a x
  obtain ⟨hy,hy'⟩ := blockCutoff_mem_Icc hq hm a y
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx hy)]
  have hd := blockCutoff_regular hq hm a x y h
  exact (mul_le_mul (add_le_add hx' hy') hd (abs_nonneg _) (by norm_num)).trans_eq (by ring)

def zStep (Z : Perturbation d) (D : Grid d L q) (J b : ℝ) (X : SetOfSites d L) (t : ReadStep d L) :=
  4 * polaronR d (4/J)^2 * totalPrice Z X (D.stepAngle J b t)

theorem zStep_nonneg (Z : Perturbation d) (D : Grid d L q) (J b : ℝ) (X : SetOfSites d L)
    (t : ReadStep d L) : 0 ≤ zStep Z D J b X t := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))

def factor (d : Dim) (C₀ ε : ℝ) := 4 * 2^d.toNat * momentFactor d C₀ ε * 16^2

structure Small (d : Dim) (J C₀ ε : ℝ) (q r : ℕ) : Prop where
  speed : factor d C₀ ε ≤ slopeFactor d * rhoStarConst d ^ 2 * polaronR d (4/J)^2
  occ : factor d C₀ ε * 64^2 * width d J q ^ d.toNat ≤ occFactor d * polaronR d (4/J)^2
  reach : 2*r ≤ q

variable {Z : Perturbation d} {ε C₀ : ℝ}

lemma cutoff_bound (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hq : q ∣ m) (hm : m ∣ L) (a : V d L) (X : SetOfSites d L)
    {ℓ N A : ℝ} (hℓ : 0 < ℓ) (hℓR : ℓ * polaronR d (4/J) = m)
    (hN : 0 < N) (ha : 0 ≤ A) {α : ℝ → ℝ}
    (hl : WindowSlope α (blockCount (blockCutoff d L q m a) X / N) (16 / (width d J q*N)) A) :
    4 * polaronR d (4/J)^2 * totalPrice Z X (fun T => α (blockCount (blockCutoff d L q m a) T / N)) ≤
    factor d C₀ ε * A^2 * ℓ^d.toNat / (polaronR d (4/J)^2 * width d J q^2 * N^2) := by
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hq0 := pos_of_dvd_torus (hq.trans hm)
  have hs : 0 < width d J q := by unfold width; positivity
  have heq : width d J q * polaronR d (4/J) = q := div_mul_cancel₀ _ hr.ne'
  obtain ⟨H,hH,hcard⟩ := support_card (d := d) hq hm a
  rw [← hℓR] at hcard
  have hb := normalized_price hA hL ht hj hc he hr rfl hℓ hs (K := 16) (by norm_num) ha hN
    (fun x y h => by rw [heq]; exact lipschitz_sq hq hm a x y h)
    hl (by positivity : 0 ≤ (2:ℝ)^d.toNat) hH hcard
  unfold factor
  rw [mul_assoc (4:ℝ)]
  exact (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

lemma slope_bound (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hq : q ∣ m) (hm : m ∣ L) (a : V d L) (X : SetOfSites d L)
    (hb : Small d J C₀ ε q Z.range)
    {ℓ A : ℝ} (hℓ : 0 < ℓ) (hℓR : ℓ * polaronR d (4/J) = m)
    (ha : 0 ≤ A) {α : ℝ → ℝ}
    (hl : WindowSlope α (blockCount (blockCutoff d L q m a) X / (rhoStarConst d*ℓ^d.toNat))
      (16 / (width d J q*(rhoStarConst d*ℓ^d.toNat))) A) :
    4 * polaronR d (4/J)^2 * totalPrice Z X
      (fun T => α (blockCount (blockCutoff d L q m a) T / (rhoStarConst d*ℓ^d.toNat))) ≤
      slopeFactor d * A^2 / (width d J q^2 * ℓ^d.toNat) := by
  have hρ := Sec1.rhoStarConst_pos d
  have hr := polaronR_pos d (show 0 < 4/J by positivity)
  have hq0 := pos_of_dvd_torus (hq.trans hm)
  have hs : 0 < width d J q := by unfold width; positivity
  apply (cutoff_bound hA hL ht hj hc he hq hm a X hℓ hℓR (by positivity) ha hl).trans
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb.speed (sq_nonneg A))
      (by positivity : 0 ≤ ℓ^d.toNat)) (by positivity))
  exact le_of_eq (by field_simp)
end Budget

end FixedU
