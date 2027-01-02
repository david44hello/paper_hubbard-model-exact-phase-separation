-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Cutoff
public import ExactHubbard.CountCharge
public import ExactHubbard.BondSwap
import Mathlib

/-! # The hopping estimate in Lemma 5.2

Exchanging a defect with a singly occupied neighbor changes the signed
block charge by the difference of the squared cutoffs, up to sign.
The squared changes therefore agree with the projected hopping price
on the set of all defects.
-/

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

lemma missing_occupancy (x : V d L) (X : Occupation d L) :
    missing (d := d) {x} X = 1 - (occupancy (d := d) X x : ℝ) := by
  rw [missing_site,occupancy,Finset.sum_boole]

lemma u_normalizer_pos {U : ℝ} (hU : 0 < U) (i : ℕ) :
    0 < rhoStarConst d * G.scale U i ^ d.toNat := by
  have hs : 0 < G.scale U i :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive i) G.grid.positive))
      (HubbardSurface.polaronR_pos d hU)
  exact mul_pos (Sec1.rhoStarConst_pos d) (pow_pos hs _)

/-- A hole and a doublon have opposite unit charges. Their exchanges
with a single electron give the same absolute change of the label. -/
lemma abs_u_exchange {U : ℝ} (hU : 0 < U) (X : Occupation d L)
    (i : ℕ) (a : V d L) {x y : V d L} (hm : moves (d := d) X x y) :
    |G.u U X i a - G.u U (exchanged (d := d) X x y) i a| =
      |G.χsq i a y - G.χsq i a x| / (rhoStarConst d * G.scale U i ^ d.toNat) := by
  unfold moves at hm
  obtain ⟨hx,hy⟩ := hm
  have hxy : x ≠ y := by
    rintro rfl
    exact hx hy
  have hs (z : V d L) :
      missing (d := d) {z} (exchanged (d := d) X x y) =
        missing (d := d) {Equiv.swap x y z} X := by
    simp only [missing_occupancy,swapped_count]
  have hy0 : missing (d := d) {y} X = 0 := by
    rw [missing_occupancy,hy,Nat.cast_one,sub_self]
  have hx1 : |missing (d := d) {x} X| = 1 := by
    rw [missing_site,Fin.sum_univ_two]
    rw [occupancy_pair] at hx
    by_cases h₀ : (x,0) ∈ X <;> by_cases h₁ : (x,1) ∈ X <;>
      simp [h₀,h₁] at hx ⊢
  rw [u,u,← sub_div,abs_div,abs_of_pos (G.u_normalizer_pos hU i),
    ← Finset.sum_sub_distrib,
    ← Finset.sum_subset (Finset.subset_univ ({x,y} : SetOfSites d L))]
  · rw [Finset.sum_pair hxy,hs x,hs y,Equiv.swap_apply_left,Equiv.swap_apply_right,hy0]
    simp only [mul_zero,sub_zero,zero_sub]
    rw [← sub_eq_add_neg,← sub_mul,abs_mul,hx1,mul_one,abs_sub_comm]
  · intro z _ hz
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz
    rw [hs,Equiv.swap_apply_of_ne_of_ne hz.1 hz.2,sub_self]

/-- The displacement of the normalized signed charge in one legal hop. -/
theorem u_hop_le (hc : G.Canonical) (hq : 2 * G.q ≤ L)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    {U : ℝ} (hU : 0 < U) (X : Occupation d L) {x y : V d L}
    (he : (torusGraph d.toNat L).Adj x y) (hm : moves (d := d) X x y) :
    |G.u U X i a - G.u U (exchanged (d := d) X x y) i a| ≤
      16 / (G.q : ℝ) / (rhoStarConst d * G.scale U i ^ d.toNat) := by
  have hqb : G.q ∣ G.sideAt i := dvd_mul_left G.q (G.mult i)
  have hbL := G.level_fits hi
  have hx := blockCutoff_mem_Icc (d := d) hqb hbL a x
  have hy := blockCutoff_mem_Icc (d := d) hqb hbL a y
  have hs := square_change _ _ _ hx.1 hx.2 hy.1 hy.2
    (blockCutoff_regular (d := d) hqb hbL a y x he.symm)
    (x ∈ faceLayer d L G.q (G.sideAt i) a)
    (blockCutoff_rel (d := d) hqb hbL a x y he)
  rw [G.abs_u_exchange hU X i a hm,G.cutoff_eq hc hq hi ha y,
    G.cutoff_eq hc hq hi ha x]
  refine div_le_div_of_nonneg_right (hs.1.trans ?_) (G.u_normalizer_pos hU i).le
  exact le_of_eq (by ring)

/-- The sites carrying either sign of defect charge. -/
def defectSites (X : Occupation d L) : SetOfSites d L :=
  Finset.univ.filter fun x => occupancy (d := d) X x ≠ 1

/-- The unsigned defect count is the signed charge plus twice the
weighted doublon count. Each doublon in the support has weight at most one. -/
lemma defect_mass_le (hc : G.Canonical) (hq : 2 * G.q ≤ L)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    {U : ℝ} (hU : 0 < U) (X : Occupation d L) :
    blockCount (blockCutoff d L G.q (G.sideAt i) a) (defectSites (d := d) X) ≤
      G.u U X i a * (rhoStarConst d * G.scale U i ^ d.toNat) +
        2 * ((FixedU.doublons (d := d) X ∩ G.support i a).card : ℝ) := by
  have hcard (S : SetOfSites d L) :
      (S.card : ℝ) = ∑ x : V d L, if x ∈ S then (1:ℝ) else 0 := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [blockCount,defectSites,Finset.sum_filter,u,
    div_mul_cancel₀ _ (G.u_normalizer_pos hU i).ne',
    hcard (FixedU.doublons (d := d) X ∩ G.support i a),
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← G.cutoff_eq hc hq hi ha x]
  by_cases hz : G.χsq i a x = 0
  · simp [support,hz]
  have hs : x ∈ G.support i a :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  have hw : G.χsq i a x ≤ 1 := by
    rw [G.cutoff_eq hc hq hi ha x]
    have h := blockCutoff_mem_Icc (d := d) (dvd_mul_left G.q (G.mult i))
      (G.level_fits hi) a x
    exact pow_le_one₀ h.1 h.2
  rw [occupancy_pair,missing_site,Fin.sum_univ_two]
  by_cases h₀ : (x,0) ∈ X <;> by_cases h₁ : (x,1) ∈ X <;>
    norm_num [FixedU.doublons,h₀,h₁,hs]
  linarith only [hw]

/-- Lemma 5.2, the sum of squared changes over the oriented defect
exchanges in `price`. The projected degree estimate counts the exceptional
fourth-power term only on the outer face layer. -/
theorem signed_hops (hc : G.Canonical) (hq : 2 * G.q ≤ L)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i)
    {U : ℝ} (hU : 0 < U) (X : Occupation d L) :
    let B := rhoStarConst d * G.scale U i ^ d.toNat
    (∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y ∧
        occupancy (d := d) X x ≠ 1 ∧ occupancy (d := d) X y = 1 then
      (G.u U X i a - G.u U (exchanged (d := d) X x y) i a)^2 else 0) ≤
      (2 * d.toNat : ℕ) * (9 * (8 / (G.q : ℝ)) ^ 2) *
        (G.u U X i a * B +
          2 * ((FixedU.doublons (d := d) X ∩ G.support i a).card : ℝ) +
          (faceLayer d L G.q (G.sideAt i) a).card * (8 / (G.q : ℝ)) ^ 2) / B ^ 2 := by
  intro B
  let χ := blockCutoff d L G.q (G.sideAt i) a
  let D := defectSites (d := d) X
  let S := faceLayer d L G.q (G.sideAt i) a
  have hB : 0 < B := G.u_normalizer_pos hU i
  have hqb : G.q ∣ G.sideAt i := dvd_mul_left G.q (G.mult i)
  have hbL := G.level_fits hi
  have hp := WeakExchange.block_price (torusGraph_degLe d.toNat L) χ D S
    (A := 1) (t := 8 / (G.q : ℝ)) (α := fun v => v) hB
    (blockCutoff_mem_Icc (d := d) hqb hbL a)
    (fun x y he => blockCutoff_regular (d := d) hqb hbL a y x he.symm)
    (fun x y he => blockCutoff_rel (d := d) hqb hbL a x y he)
    (by intro v _; simp)
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,← mul_div_assoc,
    div_mul_eq_mul_div] at hp
  calc
    _ = hopPrice (torusGraph d.toNat L) (fun Y => blockCount χ Y / B) D := by
      unfold hopPrice
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hiff : ((torusGraph d.toNat L).Adj x y ∧ x ∈ D ∧ y ∉ D) ↔
          (torusGraph d.toNat L).Adj x y ∧ occupancy (d := d) X x ≠ 1 ∧
            occupancy (d := d) X y = 1 := by
        simp [D,defectSites]
      by_cases h : (torusGraph d.toNat L).Adj x y ∧ x ∈ D ∧ y ∉ D
      · have he := hiff.mp h
        have hm : moves (d := d) X x y := he.2
        rw [ite_eq_left he,ite_eq_left h,
          ← sq_abs (G.u U X i a - G.u U (exchanged (d := d) X x y) i a),
          G.abs_u_exchange hU X i a hm,G.cutoff_eq hc hq hi ha y,
          G.cutoff_eq hc hq hi ha x,← sub_div,
          WeakExchange.move_count χ h.2.1 h.2.2]
        simp only [χ,B,div_pow,sq_abs]
      · rw [ite_eq_right (mt hiff.mpr h),ite_eq_right h]
    _ ≤ _ := by
      refine hp.trans ?_
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg B)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (G.defect_mass_le hc hq hi ha hU X) le_rfl) (by positivity)

end Layout

end ExactHubbard
