-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.TreeCost
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open WeakExchange HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

/- Adapted from the finitely supported sums in WeakExchange.LevelCost,
WeakExchange.CollarCost and WeakExchange.PathCharge.
Copyright (C) Dave Goel 2026--now. See LICENSE.
This version takes a separate nonnegative read price with explicit local bounds. -/

open PlanState

namespace Budget
variable {d : Dim} {L q M k j : ℕ} [NeZero L] {J b c : ℝ}

structure Prices (D : Grid d L q) (J b : ℝ) (X : Finset (Sites d L)) (f : ReadStep d L → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ f t
  blocks : ∀ j : ℕ, blockSide q j ∣ L → ∀ a ∈ corners d L (blockSide q j),
    f (.block j a) ≤ if 1/2 ≤ D.blockOcc J j a X then
      Scale.rate (4*slopeFactor d) (width d J q) (b/8) j *
        Scale.length (width d J q) j ^ d.toNat else 0
  collar : ∀ a ∈ corners d L q,
    ∑ t ∈ baseSteps a, f t ≤ baseFactor d b / width d J q ^ 2

variable {f : ReadStep d L → ℝ}

/-- A read family is charged only for its active members. -/
lemma block_family (hL : q ∣ L) (h2q : 2*q ≤ L) (hj : blockSide q j ∣ L)
    (_hs : 1 ≤ width d J q) (_hR : 1 ≤ polaronR d (4 / J))
    (_hb : 0 < b) (_hb' : b ≤ 1/8) (_hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) {T : Finset (Sites d L)} (hT : T ⊆ corners d L (blockSide q j)) :
    Prices (symGrid d L q hL h2q) J b X f →
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ T.image (ReadStep.block j), f t ≤
      Scale.rate (blockFactor d) s (b/8) j *
        (((T.filter fun c => (1:ℝ)/2 ≤ D.blockOcc J j c X).card:ℝ) *
          Scale.length s j ^ d.toNat) := by
  intro hf D s
  refine (Finset.sum_image_le_of_nonneg (fun t _ => hf.nonneg t)).trans ?_
  refine (Finset.sum_le_sum (fun a ha =>
    hf.blocks j hj a (hT ha))).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold D s blockFactor
  exact le_of_eq (by ring)

theorem top_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) :
    Prices (symGrid d L q hL h2q) J b X f →
    let _D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ topSteps d L q k, f t ≤
      Scale.rate (blockFactor d) s (b/8) k *
        ((torusSites d L:ℝ) / polaronR d (4/J) ^ d.toNat) := by
  intro hf D s
  have hR' := zero_lt_one.trans_le hR
  have hs' := zero_lt_one.trans_le hs
  refine (block_family hL h2q hk hs hR hb hb' hsize X (Finset.Subset.refl _) hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Scale.rate_pos (blockFactor_pos d) hs' (by positivity) k).le
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
    (pow_pos (Scale.length_pos hs' k) d.toNat).le).trans ?_
  rw [card_block_corners hk, ← width_blockSide, width, Nat.cast_pow, div_pow,
    ← mul_div_assoc, ← mul_pow, ← Nat.cast_mul, Nat.div_mul_cancel hk]
  simp [torusSites]

theorem lower_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hs : 1 ≤ width d J q) (hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : (symGrid d L q hL h2q).stateFits J b k st X) :
    Prices (symGrid d L q hL h2q) J b X f →
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ st.lowerSteps q k b, f t ≤
      16 * blockFactor d / (s ^ 5 * (b/8) ^ 3) *
        (parentFactor d * s ^ (d.toNat-1) * D.pay J st.u X) := by
  classical
  intro hf D s
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hg : 0 < b/8 := by positivity
  have hpay := D.paid_nonneg hJ st.u X
  have hpar := parentFactor_pos d
  have hn := hf.nonneg
  let A := blockFactor d
  let B := 24 * (3:ℝ) ^ (2 * d.toNat + 1) + 8
  let P := D.pay J st.u X
  have hbudget := Scale.parent_budget (blockFactor_pos d).le hs' hg k
  refine (charge_cover hn (Finset.range k) (fun j =>
    (st.opening q j b).biUnion fun p =>
      (childBlocks d L q j p).image (ReadStep.block j))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hbudget (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk := Finset.mem_range.mp hj
  have hnext := blockSide_dvd_of_top (q := q) (show j+1 ≤ k from hjk) hk
  have hcur := blockSide_dvd_of_top (q := q) hjk.le hk
  let rateJ := Scale.rate A s (b/8) j
  let ℓ := Scale.length s (j+1)
  let γ := levelGap b (j+1)
  let Q := cubes3 d L q (j+1)
  let Z := rateJ * (B * γ⁻¹ * ℓ * s ^ (d.toNat-1))
  have hrate : 0 < rateJ := Scale.rate_pos (blockFactor_pos d) hs' hg _
  have hγ : 0 < γ := levelGap_pos hb _
  have hℓ : 0 < ℓ := Scale.length_pos hs' _
  have hZ : 0 ≤ Z := by unfold Z B; positivity
  refine (charge_cover hn (st.opening q j b) (fun p =>
    (childBlocks d L q j p).image (ReadStep.block j))).trans ?_
  calc
    _ ≤ ∑ p ∈ st.opening q j b, Z * D.payOn J st.u X (Q p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hp',hr,hd⟩ := Finset.mem_filter.mp hp
      have hvol := D.lemma_3_3_b hJ hb (by linarith) hcl hfit hjk hnext hp' hr hd
      refine (block_family hL h2q hcur hs hR hb hb' hsize X (childBlocks_subset p) hf).trans ?_
      refine (mul_le_mul_of_nonneg_left hvol hrate.le).trans ?_
      exact le_of_eq (mul_assoc rateJ _ _).symm
    _ ≤ ∑ p ∈ corners d L (blockSide q (j+1)), Z * D.payOn J st.u X (Q p) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => mul_nonneg hZ (D.payOn_nonneg hJ _ _ _))
    _ ≤ Z * ((3:ℝ) ^ d.toNat * P) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (D.sum_payOn_cubes3 hJ hnext st.u X) hZ
    _ = _ := by
      change Z * _ = rateJ * ℓ / γ * (parentFactor d * s ^ (d.toNat-1) * P)
      unfold Z B parentFactor
      ring

theorem collar_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (_hq : 96 ≤ q) (hJ : 0 < J)
    (hs : 1 ≤ width d J q) (_hR : 1 ≤ polaronR d (4 / J))
    (hb : 0 < b) (hb' : b ≤ 1/8) (_hsize : 8 * 24 ≤ rhoStarConst d * width d J q)
    (X : Finset (Sites d L)) (u : Sites d L → Kind) :
    Prices (symGrid d L q hL h2q) J b X f →
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ collarSteps (d := d) q M u, f t ≤
      collarFactor d b M / s * (s ^ (d.toNat - 1) * D.pay J u X) := by
  intro hf D s
  let P := D.pay J u X
  let B := ((2:ℝ) * M + 1) ^ d.toNat
  let N := neighborsOfActive d L q M u
  have hp : 0 ≤ P := D.paid_nonneg hJ u X
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have hsD : 1 ≤ s ^ d.toNat := one_le_pow₀ hs
  have hc := baseFactor_nonneg d b
  have hN : (N.card : ℝ) ≤ (B+2) * s ^ d.toNat * P * 3 ^ d.toNat := by
    refine (show (N.card:ℝ) ≤ (active d L q M u).card * (3:ℝ) ^ d.toNat from
      by exact_mod_cast neighbors_card_le (q := q) (M := M) u).trans ?_
    refine mul_le_mul_of_nonneg_right ((D.active_count (M := M) hJ u X).trans ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hp
    have hB : 0 ≤ B := by unfold B; positivity
    change B + 1 + s ^ d.toNat ≤ _
    nlinarith
  refine (charge_cover (hf.nonneg) N (baseSteps (d := d))).trans ?_
  calc
    _ ≤ ∑ _a ∈ N, baseFactor d b / s^2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      obtain ⟨c,hc',hac⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hac
      exact hf.collar _
        (step_corner hL (Finset.mem_filter.mp hc').1 z)
    _ ≤ ((B+2) * s ^ d.toNat * P * 3 ^ d.toNat) * (baseFactor d b / s^2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by
      have he : s ^ d.toNat = s ^ (d.toNat - 1) * s := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := HubbardCoexistence.Phys.dim_two_le d; omega)]
      rw [he]
      change _ = ((B+2) * 3 ^ d.toNat * baseFactor d b) / s * (s ^ (d.toNat-1) * P)
      field_simp

lemma cover_charge (hL : q ∣ L) (h2q : 2*q ≤ L) (hk : blockSide q k ∣ L)
    (hJ : 0 < J) (hR : 1 ≤ polaronR d (4/J)) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hc : smallCharges d b c (width d J q) M)
    {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : (symGrid d L q hL h2q).stateFits J b k st X) :
    Prices (symGrid d L q hL h2q) J b X f →
    let D := symGrid d L q hL h2q
    let s := width d J q
    ∑ t ∈ st.cover q M k b, f t ≤
      Scale.rate (blockFactor d) s (b/8) k * ((torusSites d L:ℝ) / polaronR d (4/J)^d.toNat) +
      2 * c * (s ^ (d.toNat-1) * D.pay J st.u X) := by
  intro hf D s
  obtain ⟨h96,hsize,hsmall⟩ := hc
  have hs : 1 ≤ width d J q := by linarith
  have hq : 96 ≤ q := by
    have hp : 0 < polaronR d (4/J) := zero_lt_one.trans_le hR
    have h1 := (le_div_iff₀ hp).mp h96
    exact_mod_cast (show (96:ℝ) ≤ q by linarith)
  have ht := top_charge hL h2q hk hs hR hb hb' hsize X hf
  have hl := lower_charge hL h2q hk hJ hs hR hb hb' hsize hcl hfit hf
  have hco := collar_charge (M := M) hL h2q hq hJ hs hR hb hb' hsize X st.u hf
  have hn := hf.nonneg
  refine (charge_union hn _ _).trans ((add_le_add ((charge_union hn _ _).trans
    (add_le_add ht hl)) hco).trans ?_)
  rw [add_assoc]
  apply add_le_add_right
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hsmall
    (mul_nonneg (pow_nonneg (zero_le_one.trans hs) _) (D.paid_nonneg hJ st.u X)))
  unfold parentPrice
  ring


end Budget

end FixedU
