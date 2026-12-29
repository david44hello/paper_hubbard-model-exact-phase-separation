-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Charges
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c D : ℝ} {s : G.Record} {X : Occupation d L} {i : ℕ}

lemma whole_volume (U : ℝ) (hi : i ≤ G.k) :
    ((G.centers i).card:ℝ) * G.scale U i ^ d.toNat = volume d U L := by
  rw [centers,card_block_corners (G.level_fits hi),scale,Nat.cast_pow,div_pow,← mul_div_assoc,
    ← mul_pow,← Nat.cast_mul,Nat.div_mul_cancel (G.level_fits hi),volume,torusSites,Nat.cast_pow]

lemma group_children (hi : i < G.k) (f : V d L → ℝ) :
    ∑ a ∈ G.centers i, f a =
      ∑ z ∈ G.centers (i+1), ∑ a ∈ G.children (i+1) z, f a := by
  have he (z) : G.children (i+1) z = subCorners d L (G.sideAt i) (G.sideAt (i+1)) z := by
    ext; simp [children,subCorners,centers]
  simp_rw [he]
  unfold centers
  rw [← Finset.sum_biUnion (subCorners_disjoint (G.level_fits hi)),
    biUnion_subCorners (G.level_fits hi)]

lemma group_volume (U : ℝ) (hi : i < G.k) {z : V d L} (hz : z ∈ G.centers (i+1)) :
    ∑ _ ∈ G.children (i+1) z, G.scale U i ^ d.toNat = G.scale U (i+1) ^ d.toNat := by
  have hd := G.level_dvd i.le_succ
  have he : G.children (i+1) z = subCorners d L (G.sideAt i) (G.sideAt (i+1)) z := by
    ext; simp [children,subCorners,centers]
  rw [he,Finset.sum_const,nsmul_eq_mul,card_subCorners hd (G.level_fits hi) hz,
    scale,scale,Nat.cast_pow,div_pow,← mul_div_assoc,← mul_pow,← Nat.cast_mul,
    Nat.div_mul_cancel hd,div_pow]

def seen (s : G.Record) (i : ℕ) (a : V d L) :=
  if G.tag s i a = .none then (0:ℝ) else 1

lemma seen_nn (s : G.Record) (i : ℕ) (a : V d L) : 0 ≤ G.seen s i a := by
  unfold seen; split <;> norm_num

lemma seen_le (s : G.Record) (i : ℕ) (a : V d L) : G.seen s i a ≤ 1 := by
  unfold seen; split <;> norm_num

def seenVolume (U : ℝ) (s : G.Record) (i : ℕ) :=
  ∑ a ∈ G.centers i, G.seen s i a * G.scale U i ^ d.toNat

lemma seen_total (hu : 0 < U) (s : G.Record) (i : ℕ) (hi : i ≤ G.k) :
    G.seenVolume U s i ≤ volume d U L := by
  rw [← G.whole_volume U hi,← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_left
    (pow_pos (G.positive_scale hu i) _).le (G.seen_le _ _ _)

lemma seen_lower (h : G.Ready U b c D) (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hi : i < G.k) :
    G.seenVolume U s i ≤ G.scale U (i+1)^d.toNat *
      (3^d.toNat * G.pay U s X (G.centers 0)) := by
  rw [seenVolume,G.group_children hi]
  apply le_trans _ (mul_le_mul_of_nonneg_left (G.sum_pay_triple U s X hi)
    (pow_pos (G.positive_scale h.hu _) _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  by_cases he : G.expanded s (i+1) z
  · have hpay := G.contour_b hs hx h.hu h.hb h.hm h.room hi hz he
    refine le_trans ?_ (le_mul_of_one_le_right (pow_pos (G.positive_scale h.hu _) _).le hpay)
    rw [← G.group_volume U hi hz]
    exact Finset.sum_le_sum fun a _ => mul_le_of_le_one_left
      (pow_pos (G.positive_scale h.hu i) _).le (G.seen_le _ _ _)
  · apply le_trans _ (mul_nonneg (pow_pos (G.positive_scale h.hu _) _).le
      (G.pay_nonneg _ _ _ _))
    apply le_of_eq
    refine Finset.sum_eq_zero fun a ha => ?_
    obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
    have hn : G.tag s i a = .none := by
      by_contra hm
      exact he ⟨by omega,a,ha,ha',hm⟩
    simp [seen,hn]

end ExactHubbard.Layout
