-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FullCharge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

lemma missing_site (x : V d L) (X : Occupation d L) :
    missing (d := d) {x} X =
      1 - ∑ σ : Fin 2, if (x,σ) ∈ X then (1:ℝ) else 0 := by
  let B : SetOfSites d L := {x}
  have he : ((X.filter fun p => p.1 ∈ B).card : ℝ) =
      ∑ a ∈ B, ∑ i : Fin 2, if (a,i) ∈ X then (1:ℝ) else 0 := by
    have eq : X.filter (fun p => p.1 ∈ B) =
        (B ×ˢ (Finset.univ : Finset (Fin 2))).filter (fun p => p ∈ X) := by
      ext p; simp [and_comm]
    rw [eq,← Finset.sum_boole,Finset.sum_product]
  change missing (d := d) B X = _
  rw [missing,he]
  simp [B]

lemma missing_floor (x : V d L) (X : Occupation d L) : -1 ≤ missing (d := d) {x} X := by
  rw [missing_site,Fin.sum_univ_two]
  split_ifs <;> norm_num

lemma total_charge (X : Occupation d L) :
    ∑ a ∈ G.centers 0, G.cubeCharge X a = (torusSites d L:ℝ) - X.card := by
  rw [centers_zero]
  unfold cubeCharge
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,G.grid.partition,one_mul,missing_site (d := d)]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have he : (∑ x : V d L, ∑ i : Fin 2, if (x,i) ∈ X then (1:ℝ) else 0) = X.card := by
    have h : (∑ p : V d L × Fin 2, if p ∈ X then (1:ℝ) else 0) = X.card := by
      rw [Finset.sum_boole]; simp
    rw [← Finset.univ_product_univ,Finset.sum_product] at h
    exact h
  rw [he]
  simp [V,Site,torusSites]

lemma base_volume (U : ℝ) :
    ((G.centers 0).card:ℝ) * G.scale U 0 ^ d.toNat = volume d U L := by
  rw [centers_zero,card_block_corners G.grid.divides,scale,sideAt,G.base,one_mul,
    Nat.cast_pow,div_pow,← mul_div_assoc,← mul_pow,← Nat.cast_mul,
    Nat.div_mul_cancel G.grid.divides,volume,torusSites,Nat.cast_pow]

lemma crude_bound (X : Occupation d L) {a : V d L} (ha : a ∈ G.centers 0) :
    -((G.q:ℝ)^d.toNat) ≤ G.cubeCharge X a := by
  rw [G.centers_zero] at ha
  rw [← G.grid.mass a ha,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simpa using mul_le_mul_of_nonneg_left (missing_floor (d := d) x X)
    (sq_nonneg (G.grid.χ a x))

lemma missing_volume {U : ℝ} (hU : 0 < U) (s : G.Record) (X : Occupation d L) :
    ((G.centers 0 \ G.fullSet s).card:ℝ) * G.scale U 0 ^ d.toNat ≤
      G.lowVolume U s + G.scale U 0 ^ d.toNat * G.pay U s X (G.centers 0) := by
  have hc : ((G.centers 0 \ G.fullSet s).card:ℝ) ≤
      ((G.centers 0).filter fun x => G.kind s x = .void).card + G.pay U s X (G.centers 0) := by
    rw [pay,← add_assoc]
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split <;> norm_num)
    have he : G.centers 0 \ G.fullSet s =
        (G.centers 0).filter fun x => G.kind s x ≠ .full := by
      ext a; simp [fullSet]; tauto
    rw [he,← Finset.sum_boole,← Finset.sum_boole,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold kind
    split_ifs <;> simp_all
  have hv : 0 < G.scale U 0 :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive 0) G.grid.positive))
      (HubbardSurface.polaronR_pos d hU)
  rw [lowVolume,← mul_add,mul_comm]
  exact mul_le_mul_of_nonneg_left hc (pow_pos hv _).le

end Layout

end ExactHubbard
