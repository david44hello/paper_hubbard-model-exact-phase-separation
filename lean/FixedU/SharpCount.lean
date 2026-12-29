-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from the translated cube count in WeakExchange.AllOrigins.
module

public import FixedU.SharpPrice
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Count
variable {d : Dim} {L q k r M : ℕ} [NeZero L] {J b ε : ℝ}

def cost (d : Dim) (J b ε : ℝ) (q k r : ℕ) :=
  (q:ℝ)^d.toNat * (factor d (width d J q) r * 4^(k+r) / (ε * levelGap b k)) * 3^d.toNat

lemma cost_pos (d : Dim) (hJ : 0 < J) (hb : 0 < b) (hε : 0 < ε)
    (hq : 0 < q) (k r : ℕ) : 0 < cost d J b ε q k r := by
  have hs : 0 < width d J q := div_pos (Nat.cast_pos.mpr hq) (polaronR_pos d (by positivity))
  have := factor_pos d hs r
  have := levelGap_pos hb k
  unfold cost
  positivity

/-- The triple-block cover from WeakExchange.AllOrigins, with the
number of sites per base cube replaced by an occupation estimate. -/
theorem all_origins (D : Grid d L q) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8) (hm : enoughInside d b q k r)
    (hε : 0 < ε) {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X) :
    ((middleSites d J b ε (blockSide q (k+r)) X).card : ℝ) ≤
      cost d J b ε q k r * D.pay J st.u X := by
  classical
  let N := blockSide q (k+r)
  let S := middleSites d J b ε N X
  let T := corners d L N
  let Q := cubes3 d L q (k+r)
  let F := fun p => S ∩ cube N p
  let B := factor d (width d J q) r * 4^(k+r) / (ε * levelGap b k)
  have hs : 0 < width d J q := div_pos (Nat.cast_pos.mpr D.positive) (polaronR_pos d (by positivity))
  have hB : 0 < B := div_pos (mul_pos (factor_pos d hs r)
    (by positivity)) (mul_pos hε (levelGap_pos hb k))
  have hsub : S ⊆ T.biUnion F := fun z hz =>
    Finset.mem_biUnion.mpr ⟨cornerOf d L N z,cornerOf_mem_corners N z,
      Finset.mem_inter.mpr ⟨hz,mem_cube_cornerOf hj z⟩⟩
  have hS := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcast : (S.card:ℝ) ≤ ∑ p ∈ T, ((F p).card:ℝ) := by exact_mod_cast hS
  refine hcast.trans ?_
  calc
    _ ≤ ∑ p ∈ T, (q:ℝ)^d.toNat * B * D.payOn J st.u X (Q p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rcases (F p).eq_empty_or_nonempty with he|⟨z,hz⟩
      · rw [he, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (by positivity) (D.payOn_nonneg hJ _ _ _)
      obtain ⟨hzS,hzp⟩ := Finset.mem_inter.mp hz
      have hmid := (Finset.mem_filter.mp hzS).2
      have hh := test_price D hj hJ hb hb' hm hε hcl hfit hp hzp hmid
      have hn : (F p).card ≤ N ^ d.toNat :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          (Whitney.cube_card (Nat.le_of_dvd (NeZero.pos L) hj) p).le
      refine (Nat.cast_le (α := ℝ) |>.mpr hn).trans ?_
      unfold N blockSide
      push_cast
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (q:ℝ)^d.toNat * B * ((3:ℝ)^d.toNat * D.pay J st.u X) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (D.sum_payOn_cubes3 hJ hj st.u X) (by positivity)
    _ = _ := by unfold B cost; ring

theorem origin_pay (D : Grid d L q) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8) (hm : enoughInside d b q k r)
    (hε : 0 < ε) (M : ℕ) (ψ : Vec d L) :
    originMean (d := d) J b ε (blockSide q (k+r)) ψ ≤
      cost d J b ε q k r * (readingOf D J b M k).avgPay J ψ := by
  let R := readingOf D J b M k
  let E := D.entries J b M k
  rw [← reading_origin_sum R,Reading.avgPay,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨_,hcl,_,_,hfit⟩ := D.planTree_invariant (J := J) hb M k (E.get i) (List.get_mem E i)
  rw [Reading.pay,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hz : R.amplitudes i (vacant (d := d) X) = 0
  · change ‖R.leaf ψ i X‖ ^ 2 * _ ≤ _ * (‖R.leaf ψ i X‖ ^ 2 * _)
    simp [Reading.leaf,maskHoles,hz]
  rw [mul_left_comm (cost ..)]
  exact mul_le_mul_of_nonneg_left (all_origins D hj hJ hb hb' hm hε hcl (hfit _ hz))
    (sq_nonneg _)

end Count

end FixedU
