-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Complex version of the two-size exterior reduction in SquareTJ.ReductionLaw2D.
module

public import SquareTJ.ReductionStep1_2D
public import SquareTJ.OutsideCut2D
public import SquareTJ.PartitionKinetic2D
public import SquareTJ.Reduction2D
public import WeakExchange.ExteriorShape
public import WeakExchange.ExteriorSupport
public import WeakExchange.ExteriorSlope
public import WeakExchange.ExteriorLengths
public import WeakExchange.ExteriorCost
public import FixedU.ComplexSupport
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Leaf2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D SquareTJ.OutsideCut2D SquareTJ.PartitionQbar2D
open SquareTJ.PartitionKinetic2D SquareTJ.CubeColoring2D SquareTJ.Reduction2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate


open Absorb (withinDist)
/-- Planar active excess set
`A_r = {Q ∈ collar(M) | 6 ≤ dist(Q) ≤ r - 9 ∧ Q ∉ Absorb.ZCase.hotZone(r)}` of Section 8, Step 1 (K:890).
Notice that `6 ≤ dist(Q)` is `¬ withinDist .d2 L q u 5 Q`, so `A_r = ∅` for `r = 10` and every
cube in `A_r` has its `5Q` neighborhood inside the read full cubes. -/
def eligibleCubes (L q M : ℕ) [NeZero L] (R C₂ : ℝ) (u : Sites .d2 L → Kind)
    (f : CWave .d2 L) (r : ℕ) : Finset (Sites .d2 L) :=
  ((collar .d2 L q M u).filter fun Q =>
    ¬ withinDist .d2 L q u 5 Q ∧ withinDist .d2 L q u (r - 9) Q).filter fun Q =>
    Q ∉ Absorb.ZCase.hotZone .d2 L q M R C₂ u f r

variable {L : ℕ} [NeZero L]
/-- Observable of `reductionCost2D` on the truncated no-reading pair of a `TwoSizeOutcome`. -/
def costObs {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (W : Window) (q : ℕ) (R μ δ τ : ℝ) (Z : Region .d2 L) (f : CWave .d2 L)
    (Y : Region .d2 L × Region .d2 L) : NoReadObservable2D L p p₁ l l₁ :=
  fun o => reductionCost2D W q R μ δ (outcomeTruncPair τ Z f o) Y.1 Y.2

/-- **Exactness of `X` on ALL reduction costs `(U, I)`** (2D analogue of 3D
`WeakExchange.Exterior.ExactCosts`, closing the `B1/B2` sample-exactness gap). -/
def ExactCosts {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    {Z : Region .d2 L} {f : CWave .d2 L} (X : NoReadSample2DC p p₁ l l₁ Z f)
    (W : Window) (q : ℕ) (R μ δ τ : ℝ) : Prop :=
  ∀ Y : Region .d2 L × Region .d2 L, X.Exact (costObs W q R μ δ τ Z f Y)
section FiniteReduction2D

variable {q M : ℕ}

lemma eligibleCubes_subset_corners (R C₂ : ℝ) (u : Sites .d2 L → Kind)
    (g : CWave .d2 L) (r : ℕ) :
    eligibleCubes L q M R C₂ u g r ⊆ corners .d2 L q := by
  intro Q hQ
  have hc : Q ∈ collar .d2 L q M u :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  exact (Absorb.mem_collar_iff.mp hc).1

/-- For every `Q ∈ eligibleCubes L q M R C₂ u g r` (`r ≥ 10`) and every `x` with
`torusMaxDist (cornerOf q x) Q ≤ 2 * q`, both `extProfile π_I x = 1` and `psiHot q Ur x = 1`! -/
lemma eligibleCubes_phi_psi_eq_one (D : Grid .d2 L q) {r : ℕ} (hr : 10 ≤ r)
    {R C₂ : ℝ} {u : Sites .d2 L → Kind} {g : CWave .d2 L}
    {π : Law (Region .d2 L)}
    (hloc : ∀ I, 0 < π.weight I → I ⊆ thicken .d2 (2 * (q : ℝ)) (Absorb.outerRegion .d2 L q u r))
    {Q : Sites .d2 L} (hQ : Q ∈ eligibleCubes L q M R C₂ u g r)
    {x : Sites .d2 L} (hx : torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q) :
    Outside.extProfile π x * Absorb.psiHot q (Absorb.ZCase.hotCore .d2 L q M R C₂ u g r) x = 1 := by
  have hQ1 := Finset.mem_filter.mp hQ
  have hQ2 := Finset.mem_filter.mp hQ1.1
  have hQ_cor : Q ∈ corners .d2 L q := (Absorb.mem_collar_iff.mp hQ2.1).1
  have hQ_not_hz : Q ∉ Absorb.ZCase.hotZone .d2 L q M R C₂ u g r := hQ1.2
  have hQ_dist : Absorb.withinDist .d2 L q u (r - 9) Q := hQ2.2.2
  have hxc : Whitney.cornerOf q x ∈ corners .d2 L q := Whitney.cornerOf_mem_corners x
  have hpsi : Absorb.psiHot q (Absorb.ZCase.hotCore .d2 L q M R C₂ u g r) x = 1 := by
    refine (Absorb.ZCase.psiHot_eq_one_outside_three D.positive D.divides ?_).1
    intro Q' hQ' hmem
    have hQ'c : Q' ∈ corners .d2 L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ').1).1
    have hxb : torusMaxDist (Whitney.cornerOf q x) Q' ≤ 3 * q :=
      (Absorb.mem_neighborhood_iff D.positive D.divides hQ'c hxc).mp hmem
    have hQa : torusMaxDist Q Q' ≤ 5 * q := by
      have h1 : torusMaxDist Q (Whitney.cornerOf q x) ≤ 2 * q := by
        rwa [Whitney.torusMaxDist_comm]
      have htri := Whitney.torusMaxDist_triangle Q (Whitney.cornerOf q x) Q'
      omega
    exact hQ_not_hz (Finset.mem_biUnion.mpr ⟨Q', hQ',
      (Absorb.mem_neighborhood_iff D.positive D.divides hQ'c hQ_cor).mpr hQa⟩)
  have hphi : Outside.extProfile π x = 1 := by
    have hQb : torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q := hx
    have hxd : Absorb.withinDist .d2 L q u (r - 7) (Whitney.cornerOf q x) :=
      Absorb.withinDist_mono (by omega : (r - 9) + 2 ≤ r - 7)
        (Absorb.withinDist_step (by rwa [Whitney.torusMaxDist_comm]) hQ_dist)
    have hn : ∀ I, 0 < π.weight I → x ∉ I := by
      intro I hI hxI
      obtain ⟨_, y, hy, hxy⟩ := Finset.mem_filter.mp (hloc I hI hxI)
      have hxy_nat : torusMaxDist x y ≤ 2 * q := by
        have hcast : (torusMaxDist x y : ℝ) ≤ ((2 * q : ℕ) : ℝ) := by push_cast; exact hxy
        exact Nat.cast_le.mp hcast
      have hcn : torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q y) ≤ 2 * q :=
        WeakExchange.Exterior.corners_near D (k := 2) hxy_nat
      have hstep := Absorb.withinDist_step hcn hxd
      exact (Absorb.mem_outerRegion_iff D.positive D.divides u r y).mp hy
        (Absorb.withinDist_mono (by omega : (r - 7) + 2 ≤ r) hstep)
    have h1 : 1 ≤ Outside.extProfile π x ^ 2 := by
      rw [Outside.extProfile_sq]
      refine (π.mean_const 1).symm.le.trans (π.mean_le fun I hI => ?_)
      simp [hn I hI]
    nlinarith only [h1, Outside.extProfile_le_one π x, Outside.extProfile_nonneg π x]
  rw [hphi, hpsi, mul_one]

/-- Exact `S₃` payment bound: for `A = eligibleCubes L q M R C₂ u g r` (`M ≥ 20`, `r + 10 ≤ M`,
`b < 1/8`), EVERY cube in `S₃_cubes = A.biUnion (neighborhood .d2 q 3)` belongs to `collar .d2 L q M u`
with `u b = .full`, hence `(1 / s₁²) * occupation .d2 S₃_sites g ≤ 144 * rhoStarConst .d2 * M² * D.complexPayment J u g`! -/
lemma eligibleCubes_S3_occupation_le (D : Grid .d2 L q)
    {J b R C₂ : ℝ} (hJ : 0 < J) (hRJ : R = polaronR .d2 (4 / J)) (hb1 : b ≤ 1)
    {u : Sites .d2 L → Kind} {g : CWave .d2 L} (hg : D.complexAllowed J b M u g)
    (hM : 20 ≤ M) {r : ℕ} (hrM : r + 10 ≤ M) :
    let A := eligibleCubes L q M R C₂ u g r;
    let S₃_sites : Region .d2 L := (A.biUnion (neighborhood .d2 q 3)).biUnion (cube q);
    let s₁ := (q : ℝ) / R;
    (1 / s₁ ^ 2) * occupation .d2 S₃_sites g ≤
      144 * rhoStarConst .d2 * (M : ℝ) ^ 2 * D.complexPayment J u g := by
  intro A S₃_sites s₁
  have hR : 0 < R := hRJ ▸ polaronR_pos .d2 (by positivity)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr D.positive
  have hs₁ : 0 < s₁ := div_pos hq0 hR
  set S₃_cubes : Finset (Sites .d2 L) := A.biUnion (neighborhood .d2 q 3)
  have hS₃_collar : S₃_cubes ⊆ collar .d2 L q M u := by
    intro c hc
    obtain ⟨Q, hQ, hcQ⟩ := Finset.mem_biUnion.mp hc
    have hQ2 := Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1
    have hQ_cor : Q ∈ corners .d2 L q := (Absorb.mem_collar_iff.mp hQ2.1).1
    have hQ_not5 : ¬ Absorb.withinDist .d2 L q u 5 Q := hQ2.2.1
    have hQ_in : Absorb.withinDist .d2 L q u (r - 9) Q := hQ2.2.2
    have hc_cor : c ∈ corners .d2 L q := Absorb.neighborhood_subset_corners D.divides hQ_cor hcQ
    have hcQ_d : torusMaxDist c Q ≤ 3 * q :=
      (Absorb.mem_neighborhood_iff D.positive D.divides hQ_cor hc_cor).mp hcQ
    have hc_not0 : ¬ Absorb.withinDist .d2 L q u 0 c := fun h0 =>
      hQ_not5 (Absorb.withinDist_mono (by omega : 0 + 3 ≤ 5) (Absorb.withinDist_step hcQ_d h0))
    have hc_rich : (u c).rich := by
      by_contra hnr
      exact hc_not0 ((Absorb.withinDist_zero_iff hc_cor).mpr hnr)
    have hc_inM : Absorb.withinDist .d2 L q u M c := by
      have hQc_d : torusMaxDist Q c ≤ 3 * q := by rw [Whitney.torusMaxDist_comm]; exact hcQ_d
      exact Absorb.withinDist_mono (by omega : (r - 9) + 3 ≤ M) (Absorb.withinDist_step hQc_d hQ_in)
    exact Absorb.mem_collar_iff.mpr ⟨hc_cor, hc_rich, hc_inM⟩
  have hS₃_full : ∀ c ∈ S₃_cubes, u c = .full := by
    intro c hc
    obtain ⟨hc_cor, hc_rich, hc_inM⟩ := Absorb.mem_collar_iff.mp (hS₃_collar hc)
    obtain ⟨y, hy_cor, hy_nr, hcy⟩ := hc_inM
    have hne_unread : u c ≠ .unread := by
      have hyc : torusMaxDist y c ≤ M * q := by rw [Whitney.torusMaxDist_comm]; exact hcy
      exact hg.2 y hy_cor hy_nr c hc_cor hyc
    rcases hc_rich with hfull | hunread
    · exact hfull
    · exact absurd hunread hne_unread
  have hS₃_cor : S₃_cubes ⊆ corners .d2 L q := fun c hc => (Absorb.mem_collar_iff.mp (hS₃_collar hc)).1
  have hocc_cw := Outside.occupation_biUnion_le_cubeWeight D hJ (Flex.normWave g) hS₃_cor
  have hwidth_eq : width .d2 J q = s₁ := by unfold width; dsimp only [s₁]; rw [hRJ]
  rw [hwidth_eq,Flex.normWave_occ] at hocc_cw
  change occupation .d2 (S₃_cubes.biUnion (cube q)) g ≤
      (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Outside.cubeWeight D J (Flex.normWave g) S₃_cubes at hocc_cw
  have hcw_le : Outside.cubeWeight D J (Flex.normWave g) S₃_cubes ≤ 4 * (S₃_cubes.card : ℝ) * nsq g := by
    rw [Absorb.ZCase.weight_eq]
    unfold Absorb.ZCase.cubeWeight
    calc ∑ a ∈ S₃_cubes, (nsq g + ∑ ξ, ‖g ξ‖ ^ 2 * D.occ J a (holes ξ))
        ≤ ∑ _a ∈ S₃_cubes, (4 * nsq g) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hocc_3 : ∑ ξ, ‖g ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ 3 * nsq g := by
            unfold nsq; rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun ξ _ => ?_
            by_cases h0 : g ξ = 0
            · simp [h0]
            · have hfit := hg.1 ξ h0 a (hS₃_cor ha)
              rw [hS₃_full a ha] at hfit
              have hle3 : D.occ J a (holes ξ) ≤ 3 := by linarith [hfit.2]
              nlinarith [sq_nonneg ‖g ξ‖]
          linarith
      _ = 4 * (S₃_cubes.card : ℝ) * nsq g := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard_le : (S₃_cubes.card : ℝ) * nsq g ≤ 9 * (M : ℝ) ^ 2 * D.complexPayment J u g := by
    have hsub_card : (S₃_cubes.card : ℝ) ≤ ((collar .d2 L q M u).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hS₃_collar)
    have hcol := Absorb.ZCase.collar_card_mul_nsq_le D hJ u g M
    change ((collar .d2 L q M u).card : ℝ) * nsq g ≤ ((2 : ℝ) * M + 1) ^ 2 * D.complexPayment J u g at hcol
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hpoly : ((2 : ℝ) * M + 1) ^ 2 ≤ 9 * (M : ℝ) ^ 2 := by nlinarith
    have hpay_nn := D.complexPayment_nonneg hJ u g
    calc (S₃_cubes.card : ℝ) * nsq g
        ≤ ((collar .d2 L q M u).card : ℝ) * nsq g := mul_le_mul_of_nonneg_right hsub_card (nsq_nonneg g)
      _ ≤ ((2 : ℝ) * M + 1) ^ 2 * D.complexPayment J u g := hcol
      _ ≤ 9 * (M : ℝ) ^ 2 * D.complexPayment J u g := mul_le_mul_of_nonneg_right hpoly hpay_nn
  have hρ_pos := Sec1.rhoStarConst_pos .d2
  have hstep1 : occupation .d2 S₃_sites g ≤ 16 * rhoStarConst .d2 * s₁ ^ 2 * ((S₃_cubes.card : ℝ) * nsq g) := by
    calc occupation .d2 S₃_sites g
        ≤ (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Outside.cubeWeight D J (Flex.normWave g) S₃_cubes := hocc_cw
      _ ≤ (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * (4 * (S₃_cubes.card : ℝ) * nsq g) :=
          mul_le_mul_of_nonneg_left hcw_le (by positivity)
      _ = 16 * rhoStarConst .d2 * s₁ ^ 2 * ((S₃_cubes.card : ℝ) * nsq g) := by ring
  calc (1 / s₁ ^ 2) * occupation .d2 S₃_sites g
      ≤ (1 / s₁ ^ 2) * (16 * rhoStarConst .d2 * s₁ ^ 2 * ((S₃_cubes.card : ℝ) * nsq g)) :=
        mul_le_mul_of_nonneg_left hstep1 (by positivity)
    _ = 16 * rhoStarConst .d2 * ((S₃_cubes.card : ℝ) * nsq g) := by field_simp [hs₁.ne']
    _ ≤ 16 * rhoStarConst .d2 * (9 * (M : ℝ) ^ 2 * D.complexPayment J u g) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = 144 * rhoStarConst .d2 * (M : ℝ) ^ 2 * D.complexPayment J u g := by ring

/-- Universal finite-torus Proposition 7.2 constants in 2D (`d = 2`). -/
def C_red1_2D : ℝ := 2 * step1ExConst2D + 30 * (4 * rhoStarConst .d2) * (kappaConst .d2 + 2) + 100
def C_red2_2D : ℝ :=
  step1ExConst2D + 2 * ((1800 / 2 + 2 * 1800 ^ 2 + 4 * 4 ^ 2 + 901) * (4 * rhoStarConst .d2))
def C_red3_2D : ℝ := 352 * (144 * rhoStarConst .d2)
def c_D_2D : ℝ := 1 / 1764

end FiniteReduction2D
end SquareTJ.PlanarZ
