-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Cutoff
public import ExactHubbard.CountCharge
public import ExactHubbard.Grad
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

lemma missing_site_occupancy (x : V d L) (X : Occupation d L) :
    missing (d := d) {x} X = 1 - (occupancy (d := d) X x : ℝ) := by
  rw [missing_site,occupancy,Finset.sum_boole]

/-- The signed site charges sum to the missing charge of the set. -/
lemma sum_missing_site (S : SetOfSites d L) (X : Occupation d L) :
    ∑ x ∈ S, missing (d := d) {x} X = missing (d := d) S X := by
  have he : ((X.filter fun p => p.1 ∈ S).card : ℝ) =
      ∑ x ∈ S, ∑ σ : Fin 2, if (x,σ) ∈ X then (1:ℝ) else 0 := by
    have eq : X.filter (fun p => p.1 ∈ S) =
        (S ×ˢ (Finset.univ : Finset (Fin 2))).filter (fun p => p ∈ X) := by
      ext p
      simp [and_comm]
    rw [eq,← Finset.sum_boole,Finset.sum_product]
  simp_rw [missing_site (d := d)]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,missing,he]

lemma abs_missing_site_sub_le (x : V d L) (X Y : Occupation d L) :
    |missing (d := d) {x} X - missing (d := d) {x} Y| ≤ 2 := by
  have hu (Z : Occupation d L) : missing (d := d) {x} Z ≤ 1 := by
    rw [missing_site_occupancy]
    exact sub_le_self _ (Nat.cast_nonneg _)
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [missing_floor (d := d) x X,hu Y]
  · linarith only [missing_floor (d := d) x Y,hu X]

/-- Compatibility localizes the difference to `S`. Conservation of the
signed charge there permits subtraction of any constant from the weight. -/
lemma u_sub_eq_sum (U : ℝ) {X Y : Occupation d L} {S : SetOfSites d L}
    (hXY : compatible (d := d) X Y S) (i : ℕ) (a : V d L) (c : ℝ) :
    G.u U X i a - G.u U Y i a =
      (∑ x ∈ S, (G.χsq i a x - c) *
        (missing (d := d) {x} X - missing (d := d) {x} Y)) /
          (rhoStarConst d * G.scale U i ^ d.toNat) := by
  have hz : (∑ x ∈ S, (missing (d := d) {x} X - missing (d := d) {x} Y)) = 0 := by
    rw [Finset.sum_sub_distrib,sum_missing_site,sum_missing_site,hXY.2,sub_self]
  unfold u
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  simp_rw [← mul_sub,sub_mul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hz,mul_zero,sub_zero]
  symm
  refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
  rw [missing_site_occupancy,missing_site_occupancy,hXY.1 x hx,sub_self,mul_zero]

/-- Changes disjoint from the block support preserve its normalized charge,
with no connectedness assumption on the set of changed sites. -/
theorem u_eq_of_disjoint (U : ℝ) {i : ℕ} {a : V d L}
    {X Y : Occupation d L} {S : SetOfSites d L}
    (hXY : compatible (d := d) X Y S) (hd : Disjoint S (G.support i a)) :
    G.u U X i a = G.u U Y i a := by
  apply sub_eq_zero.mp
  rw [G.u_sub_eq_sum U hXY i a 0,Finset.sum_eq_zero,zero_div]
  intro x hx
  have hz : G.χsq i a x = 0 := by
    by_contra hn
    exact Finset.disjoint_left.mp hd hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  rw [hz,sub_self,zero_mul]

/-- Oscillation of the squared canonical cutoff on a connected set.
`Grad.diam` applies `Grad.path_cost` along a simple path in the induced graph. -/
lemma χsq_motion (hc : G.Canonical) {i : ℕ} (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) (hq : 2 * G.q ≤ L)
    {S : SetOfSites d L}
    (hS : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected)
    {x y : V d L} (hx : x ∈ S) (hy : y ∈ S) :
    |G.χsq i a x - G.χsq i a y| ≤ 16 * min 1 ((S.card:ℝ) / G.q) := by
  have hd : G.q ∣ G.sideAt i := dvd_mul_left G.q (G.mult i)
  have hf := G.level_fits hi
  obtain ⟨hx₀,hx₁⟩ := blockCutoff_mem_Icc (d := d) hd hf a x
  obtain ⟨hy₀,hy₁⟩ := blockCutoff_mem_Icc (d := d) hd hf a y
  have hv : Grad.VariesOn (d := d) (blockCutoff d L G.q (G.sideAt i) a) S
      (8 / (G.q:ℝ)) :=
    fun v _ w _ hvw => blockCutoff_regular (d := d) hd hf a v w hvw
  have hb : |blockCutoff d L G.q (G.sideAt i) a x -
      blockCutoff d L G.q (G.sideAt i) a y| ≤ 8 * min 1 ((S.card:ℝ) / G.q) := by
    rcases le_total (1:ℝ) ((S.card:ℝ) / G.q) with h|h
    · rw [min_eq_left h,mul_one]
      refine abs_le.mpr ⟨?_,?_⟩
      · linarith only [hx₀,hy₁]
      · linarith only [hx₁,hy₀]
    · rw [min_eq_right h]
      exact (Grad.diam hv (by positivity) hS hx hy).trans_eq (by ring)
  rw [G.cutoff_eq hc hq hi ha x,G.cutoff_eq hc hq hi ha y,
    sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx₀ hy₀)]
  exact (mul_le_mul (add_le_add hx₁ hy₁) hb (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

/-- Lemma 5.2, local motion of the normalized signed charge under a
charge-conserving change on a connected set of sites. -/
theorem local_motion (hc : G.Canonical) {i : ℕ} (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) (hq : 2 * G.q ≤ L)
    {U : ℝ} (hU : 0 < U) {S : SetOfSites d L}
    (hS : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected)
    {X Y : Occupation d L} (hXY : compatible (d := d) X Y S) :
    |G.u U X i a - G.u U Y i a| ≤
      32 * (S.card:ℝ) * min 1 ((S.card:ℝ) / G.q) /
        (rhoStarConst d * G.scale U i ^ d.toNat) := by
  obtain ⟨y⟩ := hS.nonempty
  have hy : (y : V d L) ∈ S := y.property
  have hs : 0 < G.scale U i :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive i) G.grid.positive))
      (HubbardSurface.polaronR_pos d hU)
  have hn : 0 < rhoStarConst d * G.scale U i ^ d.toNat :=
    mul_pos (Sec1.rhoStarConst_pos d) (pow_pos hs _)
  rw [G.u_sub_eq_sum U hXY i a (G.χsq i a y),abs_div,abs_of_pos hn]
  refine div_le_div_of_nonneg_right ?_ hn.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, 16 * min 1 ((S.card:ℝ) / G.q) * 2 := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [abs_mul]
      have hw := G.χsq_motion hc hi ha hq hS hx hy
      exact mul_le_mul hw (abs_missing_site_sub_le (d := d) x X Y)
        (abs_nonneg _) ((abs_nonneg _).trans hw)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring

end Layout

end ExactHubbard
