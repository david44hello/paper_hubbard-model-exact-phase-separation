-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReadVolume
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

def fixedLoss (D : ℝ) (ℓ : ℝ) := 3*D * Real.exp (-ℓ/6)

def faceCost (d : Dim) (D : ℝ) :=
  D / contourRate d + D * 3^d.toNat

lemma face_pos (d : Dim) (hd : 0 < D) : 0 < faceCost d D := by
  have := rate_pos d
  unfold faceCost
  positivity

def mixedVolume (U : ℝ) (s : G.Record) (i : ℕ) :=
  ∑ a ∈ G.centers i, if mixedTag (G.tag s i a) then G.scale U i ^ d.toNat else 0

def levelCost (U b c D : ℝ) (s : G.Record) (i : ℕ) :=
  ∑ a ∈ G.centers i, G.densityCost U b c D s i a * G.scale U i ^ d.toNat

lemma level_split (U b c D : ℝ) (s : G.Record) (i : ℕ) :
    G.levelCost U b c D s i =
    D * G.unitRate U b c i * G.mixedVolume U s i +
    D * G.unitRate U b c i * G.noise U b c i ^ 2 * G.seenVolume U s i := by
  rw [levelCost,mixedVolume,seenVolume,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ht : G.tag s i a = .none
  · simp [densityCost,tagWeight,seen,ht,mixedTag]
  simp only [densityCost,tagWeight,seen,ite_eq_right ht]
  split <;> ring

lemma mixed_cost (h : G.Ready U b c D) (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hi : i ≤ G.k) :
    D * G.unitRate U b c i * G.mixedVolume U s i ≤
      (D / contourRate d) * c * (G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.centers 0)) *
        dyad i := by
  have hd := h.hd
  have hc := h.hc.1
  have hr := rate_pos d
  have h₀ := G.positive_scale h.hu 0
  have hᵢ := G.positive_scale h.hu i
  have ht := dyad_nn i
  have hm : contourRate d * gap b i * G.mixedVolume U s i ≤
      G.scale U i * (G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.centers 0)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (G.sum_pay_baseSet U s X hi) (by positivity)) hᵢ.le)
    rw [mixedVolume,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    split
    · rename_i hm
      have hb := mul_le_mul_of_nonneg_left (G.contour_a hs hx h.hu h.hb hi ha hm) hᵢ.le
      apply le_trans _ hb
      rw [mul_left_comm (G.scale U i),← pow_succ',
        Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
    · rw [mul_zero]
      exact mul_nonneg hᵢ.le (mul_nonneg (by positivity) (G.pay_nonneg _ _ _ _))
  rw [unitRate]
  change D * (c * dyad i * gap b i / G.scale U i) * _ ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hm ht]

lemma small_noise (h : G.Ready U b c D) (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hi : i < G.k) :
    D * G.unitRate U b c i * G.noise U b c i ^ 2 * G.seenVolume U s i ≤
      D * 3^d.toNat * c * (G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.centers 0)) *
        dyad i := by
  have hd := h.hd
  have hc := h.hc.1
  have hp := G.pay_nonneg U s X (G.centers 0)
  have hn := G.unit_pos h.hu h.hb.1 hc i
  have hw := dyad_nn i
  have hl := one_le_pow₀ (n := d.toNat-1) (one_le_two.trans h.hs)
  have ht : G.noise U b c i ^ 2 * G.seenVolume U s i ≤ 3^d.toNat * G.pay U s X (G.centers 0) := by
    apply (mul_le_mul_of_nonneg_left (G.seen_lower h hs hx hi) (sq_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) (h.decay i hi)
  rw [mul_assoc (D * G.unitRate U b c i)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (G.unit_cap h hi.le) hd.le) ht
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (G.seen_nn _ _ _) (pow_pos (G.positive_scale h.hu i) _).le)) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left hl
    (show 0 ≤ D*3^d.toNat*c*G.pay U s X (G.centers 0)*dyad i by positivity)]

end ExactHubbard.Layout
