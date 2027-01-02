-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Vector-valued hot-cube bounds adapted from FixedU.ComplexHot for a separately tracked defect.
module

public import ExactHubbard.HeatOccupancy
import all WeakExchange.AbsorbHot
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb.Heat
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable {d : Dim} {L q : ℕ} [NeZero L] {ι : Type} [Fintype ι]

set_option maxHeartbeats 1600000 in
theorem kinetic_gain (d : Dim) {M_slope C₂_min : ℝ}
    (hMs : 0 ≤ M_slope) (hCmin : 1 ≤ C₂_min) :
    ∃ C₂ R_hot : ℝ, C₂_min ≤ C₂ ∧ 1 ≤ R_hot ∧
      ∀ {L q M r : ℕ} [NeZero L], 3 ≤ L → 10 ≤ r → r + 10 ≤ M →
      ∀ (D : Grid d L q) {J m_res : ℝ},
      0 < J → m_res ≤ M_slope →
      R_hot ≤ polaronR d (4 / J) → 1 ≤ width d J q →
      ∀ {ι : Type} [Fintype ι] {u : Sites d L → Kind} {f : Family ι d L}
        {e : Sites d L → ℝ}, (∀ a, 0 ≤ e a) →
      (∀ a ∈ corners d L q, withinDist d L q u (r-3) a →
        ¬withinDist d L q u (r-8) a →
        occupation d (enlarged d L q a) f ≤
          3 * (6:ℝ)^d.toNat * rhoStarConst d * (width d J q)^d.toNat * nsq f + e a) →
      let R := polaronR d (4 / J)
      let Yr := hotCubesAt d L q M R C₂ u f r
      let Ur := hotCore d L q M R C₂ u f r
      let Yz := hotZone d L q M R C₂ u f r
      1 / (2 * (5 : ℝ) ^ d.toNat) * (∑ Q ∈ Yr, fiveEnergy d R q f Q) ≤
        weightedKinetic d R (psiTildeHot q Ur) f -
          m_res * weightedOccupation (psiTildeHot q Ur) f +
          M_slope * (∑ a ∈ Yz, e a) := by
  have hρ := Sec1.rhoStarConst_pos d
  let A_pen : ℝ := M_slope+1
  have hA_pos : 0 < A_pen := by dsimp only [A_pen]; positivity
  let c5 : ℝ := 1 / (5 : ℝ) ^ d.toNat
  have hc5_pos : 0 < c5 := by dsimp only [c5]; positivity
  let ε' : ℝ := c5 / (4 * (1 + (11 : ℝ) ^ d.toNat) * A_pen)
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨C_eps, R_eps, hCeps, hReps, htwo_all⟩ := occupation_enlarged_eps d hε'_pos
  let C_vol : ℝ := max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le hCeps (le_max_left _ _)
  let C₂ : ℝ := max C₂_min (4 * (11 : ℝ) ^ d.toNat * (A_pen * C_vol) / c5)
  have hC₂_ge_min : C₂_min ≤ C₂ := le_max_left _ _
  have hC₂_ge1 : 1 ≤ C₂ := hCmin.trans hC₂_ge_min
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge1
  let K_occ : ℝ := ε' + (11 : ℝ) ^ d.toNat * (ε' + C_vol / C₂)
  refine ⟨C₂,R_eps,hC₂_ge_min,hReps,?_⟩
  intro L q M r _ hL3 hr hrM D J m_res hJ hm_res hR_ge hs₁ ι inst u f e he hf
  set R := polaronR d (4 / J)
  have hR_pos : 0 < R := polaronR_pos d (by positivity)
  set s₁ := width d J q
  set Yr := hotCubesAt d L q M R C₂ u f r
  set Yz := hotZone d L q M R C₂ u f r
  set Ur := hotCore d L q M R C₂ u f r
  have hYz_corners : Yz ⊆ corners d L q := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    exact neighborhood_subset_corners D.divides
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 haQ
  have hocc_sum : ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
      K_occ * (∑ Q ∈ Yr, fiveEnergy d R q f Q) + ∑ a ∈ Yz, e a :=
    sum_hotZone_occupation_enlarged_le hε'_pos.le D hJ hC₂_pos rfl hR_pos
      hr hrM he hf (fun a ha => htwo_all hL3 D hR_ge hs₁ ha f)
  have hwocc_le : weightedOccupation (psiTildeHot q Ur) f ≤
      ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    have hsupp_Yz : weightedOccupation (psiTildeHot q Ur) f ≤
        occupation d (Yz.biUnion (cube q)) f := by
      rw [← sum_siteOccupation_eq]
      unfold weightedOccupation
      rw [← Finset.sum_subset (Finset.subset_univ (Yz.biUnion (cube q)))]
      · refine Finset.sum_le_sum fun x _ => ?_
        have hr_mem := psiTildeHot_mem_Icc q Ur x
        have hsq1 : psiTildeHot q Ur x ^ 2 ≤ 1 := by nlinarith [hr_mem.1, hr_mem.2]
        exact mul_le_of_le_one_left (siteOccupation_nonneg x f) hsq1
      · intro x _ hx_not
        have h0 : psiTildeHot q Ur x = 0 := by
          refine (psiHot_eq_one_outside_three D.positive D.divides fun Q hQ hmem => hx_not ?_).2
          have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
          have hxc : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
          have hdist3 : torusMaxDist (Whitney.cornerOf q x) Q ≤ 3 * q :=
            (mem_neighborhood_iff D.positive D.divides hQc hxc).mp hmem
          have hmem5 : Whitney.cornerOf q x ∈ neighborhood d q 5 Q :=
            (mem_neighborhood_iff D.positive D.divides hQc hxc).mpr
              (hdist3.trans (Nat.mul_le_mul_right q (by decide : 3 ≤ 5)))
          exact Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q x,
            Finset.mem_biUnion.mpr ⟨Q, hQ, hmem5⟩,
            Whitney.mem_cube_cornerOf D.positive x⟩
        simp [h0]
    refine hsupp_Yz.trans ?_
    have hbiU : occupation d (Yz.biUnion (cube q)) f ≤ ∑ a ∈ Yz, occupation d (cube q a) f := by
      simp_rw [← sum_siteOccupation_eq]
      have hgen : ∀ T : Finset (Sites d L),
          ∑ x ∈ T.biUnion (cube q), siteOccupation x f ≤
            ∑ a ∈ T, ∑ x ∈ cube q a, siteOccupation x f := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := cube q a) (s₂ := T.biUnion (cube q))
            (f := fun x => siteOccupation x f)
          have hint : 0 ≤ ∑ x ∈ cube q a ∩ T.biUnion (cube q), siteOccupation x f :=
            Finset.sum_nonneg fun x _ => siteOccupation_nonneg x f
          linarith
      exact hgen Yz
    refine hbiU.trans (Finset.sum_le_sum fun a ha => ?_)
    have hac : a ∈ corners d L q := hYz_corners ha
    rw [enlarged_eq_nearCube_one D.positive D.divides hac]
    unfold occupation
    refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_inter_left (cube_subset_nearCube 1 a))
  have hm_pen : m_res * weightedOccupation (psiTildeHot q Ur) f ≤
      M_slope * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    calc
      m_res * weightedOccupation (psiTildeHot q Ur) f
        ≤ M_slope * weightedOccupation (psiTildeHot q Ur) f :=
          mul_le_mul_of_nonneg_right hm_res (weightedOccupation_nonneg _ _)
      _ ≤ M_slope * ∑ a ∈ Yz, occupation d (enlarged d L q a) f :=
          mul_le_mul_of_nonneg_left hwocc_le hMs

  have hcoeff : A_pen * K_occ ≤ c5/2 := by
    have h1 : A_pen * ((1+(11:ℝ)^d.toNat)*ε') = c5/4 := by
      unfold ε'
      field_simp
    have h2 : ((11:ℝ)^d.toNat*(A_pen*C_vol)) / C₂ ≤ c5/4 := by
      have hge : 4 * (11:ℝ)^d.toNat * (A_pen*C_vol) / c5 ≤ C₂ := le_max_right _ _
      rw [div_le_iff₀ hC₂_pos]
      have hm := (div_le_iff₀ hc5_pos).mp hge
      linarith only [hm]
    have hexp : A_pen * K_occ = A_pen * ((1+(11:ℝ)^d.toNat)*ε') +
        ((11:ℝ)^d.toNat * (A_pen*C_vol)) / C₂ := by
      unfold K_occ
      ring
    linarith only [h1,h2,hexp]
  have hkn : 0 ≤ K_occ := by unfold K_occ; positivity
  have hsumK_nn : 0 ≤ ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
    Finset.sum_nonneg fun Q _ => fiveEnergy_nonneg R q f Q
  have hM := mul_le_mul_of_nonneg_left hocc_sum hMs
  have hC := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (show M_slope ≤ A_pen by unfold A_pen; linarith)
       hkn).trans hcoeff) hsumK_nn
  have hwkin_ge : c5 * ∑ Q ∈ Yr, fiveEnergy d R q f Q ≤
      weightedKinetic d R (psiTildeHot q Ur) f := by
    have h := sum_hotCubesAt_le_weightedKinetic D.positive D.divides
      (M := M) (r := r) (R := R) (C₂ := C₂) (u := u) (f := f)
    have hm := mul_le_mul_of_nonneg_left h hc5_pos.le
    refine hm.trans (le_of_eq ?_)
    dsimp only [c5]
    field_simp
    rfl
  have hgoal_eq : (1 / (2 * (5 : ℝ) ^ d.toNat)) = c5 / 2 := by
    dsimp only [c5]; ring
  rw [hgoal_eq]
  linarith only [hm_pen,hM,hC,hwkin_ge]


end WeakExchange.Absorb.Heat
