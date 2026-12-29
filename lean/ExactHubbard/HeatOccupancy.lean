-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Vector-valued hot-cube bounds adapted from FixedU.ComplexHot for a separately tracked defect.
module

public import ExactHubbard.VectorHeat
import all WeakExchange.AbsorbHot
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb.Heat
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable {d : Dim} {L q : ℕ} [NeZero L] {ι : Type} [Fintype ι]

lemma sum_hotZone_occupation_enlarged_le {ε' C_eps : ℝ} (hε' : 0 ≤ ε')
    (D : Grid d L q)
    {J R C₂ : ℝ} (_hJ : 0 < J) (hC₂ : 0 < C₂)
    (hR_eq : R = polaronR d (4 / J)) (hR : 0 < R)
    {M r : ℕ} (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : Family ι d L} {e : Sites d L → ℝ} (he : ∀ a, 0 ≤ e a)
    (hf : ∀ a ∈ corners d L q, withinDist d L q u (r-3) a →
      ¬withinDist d L q u (r-8) a →
      occupation d (enlarged d L q a) f ≤
        3 * (6:ℝ)^d.toNat * rhoStarConst d * ((q:ℝ)/R)^d.toNat * nsq f + e a)
    (htwo : ∀ a ∈ corners d L q,
      occupation d (enlarged d L q a) f ≤
        ε' * fiveEnergy d R q f a + C_eps * ((q : ℝ) / R) ^ d.toNat * nsq f) :
    let Yr := hotCubesAt d L q M R C₂ u f r
    let Yz := hotZone d L q M R C₂ u f r
    ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
      (ε' + (11 : ℝ) ^ d.toNat *
        (ε' + (max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)) / C₂)) *
        (∑ Q ∈ Yr, fiveEnergy d R q f Q) + ∑ a ∈ Yz, e a := by
  intro Yr Yz
  set s₁ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := by
    have := D.positive
    dsimp only [s₁]
    positivity
  set C_vol := max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)
  have hρ_pos := Sec1.rhoStarConst_pos d
  have hC_vol_nn : 0 ≤ C_vol := le_trans (by positivity) (le_max_right _ _)
  have hwidth_eq : width d J q = s₁ := by unfold width; rw [← hR_eq]
  have hYz_corners : Yz ⊆ corners d L q := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    exact neighborhood_subset_corners D.divides
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 haQ
  have hYz_dist : ∀ a ∈ Yz, withinDist d L q u (r - 3) a := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
    have hac : a ∈ corners d L q := hYz_corners ha
    have hQd : withinDist d L q u (r - 8) Q := (Finset.mem_filter.mp hQ).2
    have hdist : torusMaxDist Q a ≤ 5 * q := by
      rw [Whitney.torusMaxDist_comm]
      exact (mem_neighborhood_iff D.positive D.divides hQc hac).mp haQ
    have hstep := withinDist_step hdist hQd
    rwa [show r - 8 + 5 = r - 3 by omega] at hstep
  have hper_a : ∀ a ∈ Yz,
      occupation d (enlarged d L q a) f - e a ≤
        (if a ∈ Yr then ε' * fiveEnergy d R q f a else 0) +
          (ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f := by
    intro a haYz
    have hac : a ∈ corners d L q := hYz_corners haYz
    have he0 := he a
    have haM : withinDist d L q u M a :=
      withinDist_mono (by omega : r - 3 ≤ M) (hYz_dist a haYz)
    by_cases haYr : a ∈ Yr
    · rw [ite_eq_left haYr]
      have ht := htwo a hac
      have h1 : C_eps ≤ C_vol := le_max_left _ _
      have h2 : 0 ≤ ε' * C₂ := mul_nonneg hε' hC₂.le
      have h3 : 0 ≤ s₁ ^ d.toNat * nsq f := mul_nonneg (by positivity) (nsq_nonneg f)
      nlinarith
    · rw [ite_eq_right haYr, zero_add]
      by_cases haY : a ∈ hotCubes d L q M R C₂ u f
      · have hnot8 : ¬ withinDist d L q u (r - 8) a :=
          fun h8 => haYr (Finset.mem_filter.mpr ⟨haY, h8⟩)
        have hle_vol : 3 * (6 : ℝ) ^ d.toNat * rhoStarConst d ≤ ε' * C₂ + C_vol :=
          (le_max_right _ _).trans (le_add_of_nonneg_left (mul_nonneg hε' hC₂.le))
        exact (sub_le_iff_le_add.mpr (hf a hac (hYz_dist a haYz) hnot8)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_vol
            (by positivity)) (nsq_nonneg f))
      · have hlt_K : fiveEnergy d R q f a < C₂ * s₁ ^ d.toNat * nsq f := by
          by_contra hge
          exact haY (Finset.mem_filter.mpr ⟨hac, haM, le_of_not_gt hge⟩)
        have ht := htwo a hac
        have h1 : C_eps ≤ C_vol := le_max_left _ _
        have h2 : ε' * fiveEnergy d R q f a ≤ ε' * (C₂ * s₁ ^ d.toNat * nsq f) :=
          mul_le_mul_of_nonneg_left hlt_K.le hε'
        have h3 : 0 ≤ s₁ ^ d.toNat * nsq f := mul_nonneg (by positivity) (nsq_nonneg f)
        nlinarith
  have hYr_sub : Yr ⊆ Yz := fun Q hQ =>
    Finset.mem_biUnion.mpr ⟨Q, hQ, mem_neighborhood_self q 5 Q⟩
  have hYz_card : (Yz.card : ℝ) ≤ (11 : ℝ) ^ d.toNat * (Yr.card : ℝ) := by
    have hnat : Yz.card ≤ Yr.card * 11 ^ d.toNat := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using Finset.sum_le_sum (s := Yr) fun Q _ =>
        neighborhood_card (d := d) (L := L) (q := q) (r := 5) Q
    have hc : (Yz.card : ℝ) ≤ (Yr.card : ℝ) * (11 : ℝ) ^ d.toNat := by exact_mod_cast hnat
    linarith
  have hYr_sum : (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) ≤
      (1 / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
    have h1 : ∑ _Q ∈ Yr, (C₂ * s₁ ^ d.toNat * nsq f) ≤ ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
      Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / C₂ by positivity)
    linarith [show (1 / C₂) * ((Yr.card : ℝ) * (C₂ * s₁ ^ d.toNat * nsq f)) =
      (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) by field_simp [hC₂.ne']]
  rw [← sub_le_iff_le_add,← Finset.sum_sub_distrib]
  calc
    (∑ a ∈ Yz, (occupation d (enlarged d L q a) f - e a))
      ≤ (∑ a ∈ Yz, if a ∈ Yr then ε' * fiveEnergy d R q f a else 0) +
          ∑ _a ∈ Yz, ((ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hper_a
    _ = ε' * (∑ Q ∈ Yr, fiveEnergy d R q f Q) +
          (Yz.card : ℝ) * ((ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hYr_sub, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ε' * (∑ Q ∈ Yr, fiveEnergy d R q f Q) +
          ((11 : ℝ) ^ d.toNat * (ε' * C₂ + C_vol)) *
            ((Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f)) := by
        have hm := mul_le_mul_of_nonneg_right hYz_card
          (show 0 ≤ (ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f by
            have := nsq_nonneg f; positivity)
        linarith
    _ ≤ ε' * (∑ Q ∈ Yr, fiveEnergy d R q f Q) +
          ((11 : ℝ) ^ d.toNat * (ε' * C₂ + C_vol)) *
            ((1 / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hYr_sum (by positivity))
    _ = (ε' + (11 : ℝ) ^ d.toNat * (ε' + C_vol / C₂)) *
          ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
        field_simp [hC₂.ne']


end WeakExchange.Absorb.Heat
