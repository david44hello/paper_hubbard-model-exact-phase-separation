-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SignedHops
public import ExactHubbard.NodeSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c : ℝ} {i : ℕ} {a : V d L}

def moveSum (X : Occupation d L) (β : Occupation d L → ℝ) :=
  ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y ∧
    occupancy (d := d) X x ≠ 1 ∧ occupancy (d := d) X y = 1 then
    (β X - β (exchanged (d := d) X x y))^2 else 0

def weightVolume (U : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) :=
  G.scale U i ^ d.toNat + ((FixedU.doublons (d := d) X ∩ G.support i a).card:ℝ)

def edgeRatio (U : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) :=
  G.weightVolume U i a X / ((G.q:ℝ)^2 * G.scale U i ^ (2*d.toNat))

def edgeConst (d : Dim) :=
  ((2*d.toNat:ℕ):ℝ) * (9*8^2) * (4*rhoStarConst d + 1538) / rhoStarConst d ^ 2

lemma weightVolume_ge (U : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) :
    G.scale U i ^ d.toNat ≤ G.weightVolume U i a X :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma edge_nn (hu : 0 < U) (i : ℕ) (a : V d L) (X : Occupation d L) :
    0 ≤ G.edgeRatio U i a X := by
  have := G.positive_scale hu i
  unfold edgeRatio weightVolume
  positivity

lemma layer_price (hu : 0 < U) (hi : i ≤ G.k) (hs : 1 ≤ G.scale U 0)
    (hl : 1 ≤ G.scale U i) (a : V d L) :
    ((faceLayer d L G.q (G.sideAt i) a).card:ℝ) * (8/(G.q:ℝ))^2 ≤
      1536 * G.scale U i ^ d.toNat := by
  have h := card_faceLayer_le_sq (d := d) (dvd_mul_left G.q (G.mult i)) (G.level_fits hi) a
  have h' : ((faceLayer d L G.q (G.sideAt i) a).card:ℝ) ≤ 24*(G.sideAt i:ℝ)^2 := by
    exact_mod_cast h
  have hR := HubbardSurface.polaronR_pos d hu
  have hs₀ := zero_lt_one.trans_le hs
  have hl' := zero_lt_one.trans_le hl
  apply (mul_le_mul_of_nonneg_right h' (sq_nonneg _)).trans
  rw [← G.scale_identity hu,G.q_eq hu]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl
    (show 2 ≤ d.toNat by cases d <;> decide)) (by norm_num : (0:ℝ) ≤ 1536))
  field_simp
  nlinarith

lemma hop_sum (hcan : G.Canonical) (hq : 2*G.q ≤ L)
    (hi : i ≤ G.k) (ha : a ∈ G.centers i) (hu : 0 < U) (hs : 1 ≤ G.scale U 0)
    (hl : 1 ≤ G.scale U i) (X : Occupation d L) (hv : G.u U X i a ≤ 4) :
    moveSum (d := d) X (fun Y => G.u U Y i a) ≤ edgeConst d * G.edgeRatio U i a X := by
  apply (G.signed_hops hcan hq hi ha hu X).trans
  have hr := Sec1.rhoStarConst_pos d
  have hp := G.positive_scale hu i
  have hq' := G.grid.positive
  have he : G.u U X i a * (rhoStarConst d * G.scale U i ^ d.toNat) +
      2*((FixedU.doublons (d := d) X ∩ G.support i a).card:ℝ) +
      ((faceLayer d L G.q (G.sideAt i) a).card:ℝ) * (8/(G.q:ℝ))^2 ≤
      (4*rhoStarConst d + 1538) * G.weightVolume U i a X := by
    have h := mul_le_mul_of_nonneg_right hv
      (show 0 ≤ rhoStarConst d * G.scale U i ^ d.toNat by positivity)
    have hn := Nat.cast_nonneg (α := ℝ) (FixedU.doublons (d := d) X ∩ G.support i a).card
    unfold weightVolume
    linarith only [h,G.layer_price hu hi hs hl a,hn,mul_nonneg hr.le hn,pow_pos hp d.toNat]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
    (sq_nonneg _)).trans_eq
  rw [edgeConst,edgeRatio,Nat.mul_comm 2 d.toNat,pow_mul]
  field_simp

end ExactHubbard.Layout
