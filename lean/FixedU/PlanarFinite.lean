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
public import FixedU.PlanarExchange
public import FixedU.PlanarTrace
public import FixedU.PlanarSplit
public import FixedU.PlanarExcess
import all FixedU.PlanarSplit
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

section FiniteReduction2D
variable {L q M : ℕ} [NeZero L]

set_option maxHeartbeats 2800000 in
/-- **Finite-torus 2D Proposition 7.2 assembly**: combines Steps 1–5 at a single radius `r`
for the literal 50/50 two-size `PartDraw` sample `X : NoReadSample2DC p p₁ l l₁ Z g`! -/
theorem prop_7_2_finite_2d {p p₁ l l₁ r : ℕ} [NeZero p] [NeZero p₁]
    (hL : IsEvenTorusSize L) (hL3 : 3 ≤ L) (hq : 2 ≤ q) (D : Grid .d2 L q)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (W : Window) {J b w C₂ R m μ δ τ ξ : ℝ}
    (hα_lo : alphaMin2D ≤ W.α) (hα_hi : W.α ≤ 1)
    (hJ : 0 < J) (hRJ : R = polaronR .d2 (4 / J))
    (hb1 : b ≤ 1) (hw : 0 < w)
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hτ0 : 0 < τ) (hτ_le : τ ≤ δ) (hξ : 0 < ξ)
    (hM : 20 ≤ M) (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    (hR_le_q : R ≤ (q : ℝ)) (h8l : 8 * l ≤ q) (h2l₁ : 2 * l₁ ≤ q)
    (hsurf_q : 10 * w * R + 6 * (l : ℝ) ≤ (q : ℝ))
    (hWstop_q : W.stop ≤ q) (hL14q : 14 * q ≤ L)
    (hL_small : 100 * l + 6 < L) (hL_large : 100 * l₁ + 6 < L)
    -- Asymptotic smallness hypotheses at `(R, L)` with `δ' := δ / 100`:
    (hslope_diff : |R ^ 2 * m - R ^ 2 * μ| ≤ δ / 100)
    (hμ_bd : |R ^ 2 * μ| ≤ kappaConst .d2 + 1)
    (hstep1_small : 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤ δ)
    (hstep1_surf : 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * ((q : ℝ) / R) ≤ 1)
    (hsec8_stop : (728 ^ 3 / (δ / 100) ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ)) ≤ 1)
    (htrunc_small : 8 * (1 + 1 / (δ / 100)) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2) ≤ δ / 100)
    (hchem_loss : (kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) ≤ δ / 100)
    (hvol_xi : 8 / (L : ℝ) ≤ ξ)
    -- State & exact sample:
    {u : Sites .d2 L → Kind} {g : CWave .d2 L} (hg : D.complexAllowed J b M u g) (hunit : nsq g = 1)
    (X : NoReadSample2DC p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) g)
    (hexact : ExactCosts X W q R μ δ τ)
    -- Small-cell & large-cell Theorem 3.1 bounds on the cutoff wave functions:
    (h31_small : ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
      (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q : ℝ)) →
      let s₁ := (q : ℝ) / R;
      let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
      -(δ / 100) * (Absorb.ZCase.weightedKinetic .d2 R χ g + Absorb.ZCase.weightedOccupation χ g +
        s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R suppChi) g) ≤
        D_chiC p l W R χ hχ g)
    (h31_large : ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
      (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q : ℝ)) →
      let s₁ := (q : ℝ) / R;
      let suppChi : Region .d2 L := Finset.univ.filter fun x => χ x ≠ 0;
      -(δ / 100) * (Absorb.ZCase.weightedKinetic .d2 R χ g + Absorb.ZCase.weightedOccupation χ g +
        s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R suppChi) g) ≤
        D_chiC p₁ l₁ W R χ hχ g) :
    let O_r := Absorb.outerRegion .d2 L q u r;
    let π_I := Exterior.law hq p l O_r;
    let Ur := Absorb.ZCase.hotCore .d2 L q M R C₂ u g r;
    let ψ_r := Absorb.psiHot q Ur;
    let hψ_r : ∀ x, ψ_r x ∈ Set.Icc (0 : ℝ) 1 := fun x => Absorb.psiHot_mem_Icc q Ur x;
    let s₁ := (q : ℝ) / R;
    ∃ (S_φ S_ψ : Finset (Sites .d2 L)),
      S_φ ⊆ Absorb.collarBoundary .d2 q O_r ∧
      S_ψ ⊆ Absorb.ZCase.hotZone .d2 L q M R C₂ u g r ∧
      π_I.mean (fun I => X.ν.mean (fun σ =>
          (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ)) +
        Absorb.ZCase.weightedKinetic .d2 R (Absorb.psiTildeHot q Ur) g -
        (R ^ 2 * m) * Absorb.ZCase.weightedOccupation (Absorb.psiTildeHot q Ur) g +
        c_D_2D * ∑ Q ∈ eligibleCubes L q M R C₂ u g r, D_pos_physC p₁ l₁ q W R g Q -
        C_red1_2D * δ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) -
        C_red2_2D * Absorb.ZCase.cubeWeight D J g S_φ -
        C_red2_2D * Absorb.ZCase.cubeWeight D J g S_ψ -
        C_red3_2D * (M : ℝ) ^ 2 * D.complexPayment J u g -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      π_I.mean (fun I => Flex.activeExterior .d2 R (R ^ 2 * m) Iᶜ (Outside.nonVoidZone .d2 L q u) g) := by
  intro O_r π_I Ur ψ_r hψ_r s₁
  refine ⟨Absorb.collarBoundary .d2 q O_r, Absorb.ZCase.hotZone .d2 L q M R C₂ u g r,
    Finset.Subset.refl _, Finset.Subset.refl _, ?_⟩
  have hR : 0 < R := hRJ ▸ polaronR_pos .d2 (by positivity)
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr D.positive
  have hs₁_pos : 0 < s₁ := div_pos hq0 hR
  have hs₁_ge1 : 1 ≤ s₁ := (one_le_div hR).mpr hR_le_q
  have hs₁R : s₁ * R = (q : ℝ) := div_mul_cancel₀ _ hR.ne'
  have hs₁_width : width .d2 J q = s₁ := by unfold width; dsimp only [s₁]; rw [hRJ]
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hα_pos : 0 < W.α := by have : (0.466 : ℝ) ≤ W.α := hα_lo; linarith
  let δ' : ℝ := δ / 100
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'1 : δ' ≤ 1 := by dsimp only [δ']; linarith
  let Z := Outside.nonVoidZone .d2 L q u
  let φ_C := g
  let S_φ := Absorb.collarBoundary .d2 q O_r
  let S_ψ := Absorb.ZCase.hotZone .d2 L q M R C₂ u g r
  let S₂ := S_φ ∪ S_ψ
  let S₂_reg := S₂.biUnion (cube q)
  let S₁ := Outside.extNonVoidCubes .d2 L q π_I u
  let ψt_r := Absorb.psiTildeHot q Ur
  let ϕ : Sites .d2 L → ℝ := fun x => Outside.extProfile π_I x * ψ_r x
  have hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (Outside.extProfile_nonneg π_I x) (hψ_r x).1,
     (mul_le_of_le_one_right (Outside.extProfile_nonneg π_I x) (hψ_r x).2).trans
       (Outside.extProfile_le_one π_I x)⟩
  -- Surface & cutoff geometry for `π_I = Exterior.law hq p l O_r`
  have hshape : SurfaceLaw .d2 R w 10 q O_r π_I :=
    Exterior.shape D hp h8l hsurf_q u r
  have hloc := fun I (hi : 0 < π_I.weight I) => Exterior.snapped_loc hp h8l hqL hi
  have hsup := Absorb.ZCase.profile_hot (R := R) (M := M) (C₂ := C₂) (f := g) (r := r) D (by omega)
    (fun I hi => (hloc I hi).1)
  have hS₂_cor : S₂ ⊆ corners .d2 L q :=
    Finset.union_subset (Absorb.collarBoundary_subset_corners D.divides _) (Absorb.ZCase.hotZone_subset D)
  obtain ⟨_, hφ_lip, _, hφ_lap⟩ := WeakExchange.Quartic.section8_profile (d := .d2) hL3 hq p l O_r
  have hprofile := Absorb.ZCase.support_split D (by omega) hw hR hshape hWstop_q M r C₂ u g
  have hS₁_act : S₁ ⊆ active .d2 L q M u :=
    Exterior.ext_nonvoid D (fun I hi => (hloc I hi).2) (by omega : r + 3 ≤ M)
  have hM_occ_eq : (2 : ℝ) ^ Dim.d2.toNat * rhoStarConst .d2 = 4 * rhoStarConst .d2 := by
    norm_num [Dim.toNat]
  let M_occ : ℝ := 4 * rhoStarConst .d2
  have hM_occ_pos : 0 < M_occ := by dsimp only [M_occ]; linarith [Sec1.rhoStarConst_pos .d2]
  have hocc_S₂ : occupation .d2 S₂_reg g ≤ M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₂ := by
    have h1 := Outside.occupation_biUnion_le_cubeWeight D hJ (Flex.normWave g) hS₂_cor
    rw [hs₁_width, Flex.normWave_occ, Absorb.ZCase.weight_eq] at h1
    change occupation .d2 S₂_reg g ≤ (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₂ at h1
    dsimp only [M_occ]; norm_num at h1; exact h1
  let A_supp : Region .d2 L := Finset.univ.filter fun x => ϕ x ≠ 0
  have hA_ext : ∀ x ∈ A_supp, Outside.extProfile π_I x ≠ 0 := fun x hx h0 =>
    (Finset.mem_filter.mp hx).2 (by dsimp only [ϕ]; rw [h0, zero_mul])
  obtain ⟨hocc_th_S₁, hocc_A_S₁⟩ := Outside.occupation_thicken_le_extNonVoidCubes D hqL hJ
    hR.le hR_le_q π_I hA_ext (u := u) (b := b) (f := Flex.normWave g)
      (fun η hη => hg.1 η (by simpa [Flex.normWave] using hη))
  rw [hs₁_width, Flex.normWave_occ, Absorb.ZCase.weight_eq] at hocc_th_S₁ hocc_A_S₁
  change occupation .d2 (thicken .d2 R A_supp) g ≤
      (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₁ at hocc_th_S₁
  change occupation .d2 A_supp g ≤
      (2 : ℝ) ^ 2 * rhoStarConst .d2 * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₁ at hocc_A_S₁
  have hocc_A_S₁' : occupation .d2 A_supp g ≤ M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₁ := by
    dsimp only [M_occ]; norm_num at hocc_A_S₁; exact hocc_A_S₁
  have hocc_th_S₁' : occupation .d2 (thicken .d2 R A_supp) g ≤
      M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₁ := by
    dsimp only [M_occ]; norm_num at hocc_th_S₁; exact hocc_th_S₁
  have hcw_S₁_le : Absorb.ZCase.cubeWeight D J g S₁ ≤ Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) :=
    Absorb.ZCase.cubeWeight_mono D hJ g hS₁_act
  have hcw_act_nn : 0 ≤ Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) :=
    Absorb.ZCase.cubeWeight_nonneg D hJ g _
  have hwo_ϕ_le : Absorb.ZCase.weightedOccupation ϕ g ≤
      M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by
    have h1 := Outside.weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) A_supp
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩) g
    have h2 : M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₁ ≤
        M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) :=
      mul_le_mul_of_nonneg_left hcw_S₁_le (by positivity)
    exact h1.trans (hocc_A_S₁'.trans h2)
  have hth_ϕ_le : s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R A_supp) g ≤
      M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by
    have hinv_le : s₁⁻¹ ^ 2 ≤ 1 := by
      have h1 : s₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs₁_ge1
      nlinarith [inv_nonneg.mpr hs₁_pos.le]
    have h2 : occupation .d2 (thicken .d2 R A_supp) g ≤
        M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) :=
      hocc_th_S₁'.trans (mul_le_mul_of_nonneg_left hcw_S₁_le (by positivity))
    have hocc_nn : 0 ≤ occupation .d2 (thicken .d2 R A_supp) g := by
      unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    exact (mul_le_of_le_one_left hocc_nn hinv_le).trans h2
  -- Lipschitz bound `≤ 1804 / q` for `ϕ = extProfile π_I * ψ_r`
  have hϕ_lip : ∀ x y : Sites .d2 L, (torusGraph 2 L).Adj x y → |ϕ x - ϕ y| ≤ 1804 / (q : ℝ) := by
    intro x y hadj
    have h1 : |Outside.extProfile π_I x - Outside.extProfile π_I y| ≤ 1800 / (q : ℝ) := by
      exact (hφ_lip y x hadj.symm).trans
        (div_le_div_of_nonneg_right (by norm_num : (1460 : ℝ) ≤ 1800) hq0.le)
    have h2 : |ψ_r x - ψ_r y| ≤ 4 / (q : ℝ) := (Absorb.psiHot_lipschitz D.positive Ur hadj).1
    have hdec : ϕ x - ϕ y =
        (Outside.extProfile π_I x - Outside.extProfile π_I y) * ψ_r x +
        Outside.extProfile π_I y * (ψ_r x - ψ_r y) := by dsimp only [ϕ]; ring
    rw [hdec]
    calc |(Outside.extProfile π_I x - Outside.extProfile π_I y) * ψ_r x +
            Outside.extProfile π_I y * (ψ_r x - ψ_r y)|
        ≤ |(Outside.extProfile π_I x - Outside.extProfile π_I y) * ψ_r x| +
          |Outside.extProfile π_I y * (ψ_r x - ψ_r y)| := abs_add_le _ _
      _ = |Outside.extProfile π_I x - Outside.extProfile π_I y| * |ψ_r x| +
          |Outside.extProfile π_I y| * |ψ_r x - ψ_r y| := by rw [abs_mul, abs_mul]
      _ ≤ (1800 / (q : ℝ)) * 1 + 1 * (4 / (q : ℝ)) := add_le_add
          (mul_le_mul h1 (by rw [abs_of_nonneg (hψ_r x).1]; exact (hψ_r x).2) (abs_nonneg _) (by positivity))
          (mul_le_mul (by rw [abs_of_nonneg (Outside.extProfile_nonneg π_I y)]; exact Outside.extProfile_le_one π_I y)
            h2 (abs_nonneg _) zero_le_one)
      _ = 1804 / (q : ℝ) := by ring
  -- Define the 50/50 expectations `H, q_E, n_E, A_vol, Q_star_trunc, Q_star_raw, loss_ϕ`
  let H : ℝ := π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).qbar W R Iᶜ))
  let q_E : ℝ := π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ))
  let n_E : ℝ := π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).localTrace Iᶜ))
  let A_vol : ℝ := π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2))
  let loss_ϕ : ℝ := noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeRawPair φ_C o) ϕ hϕ).localTrace (outcomeRegion τ Z o)ᶜ)
  -- Exact decomposition of the sample LHS using `hexact`
  have hX_eq : π_I.mean (fun I => X.ν.mean (fun σ =>
      (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
      (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ)) =
      (1 - δ) * (H - (R ^ 2 * μ) * n_E + A_vol) + (δ / 4) * q_E := by
    have hper_I : ∀ I : Region .d2 L,
        X.ν.mean (fun σ =>
          (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ) =
        (1 - δ) * (noReadLabelMean2DC p p₁ l l₁ g (fun o =>
            (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).qbar W R Iᶜ) -
          (R ^ 2 * μ) * noReadLabelMean2DC p p₁ l l₁ g (fun o =>
            (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).localTrace Iᶜ) +
          noReadLabelMean2DC p p₁ l l₁ g (fun o =>
            exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2)) +
        (δ / 4) * noReadLabelMean2DC p p₁ l l₁ g (fun o =>
          (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ) := by
      intro I
      have he := hexact (Ur, I)
      change X.ν.mean (fun σ =>
          (1 - δ) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (X.cut τ σ) ψ_r hψ_r).q W R Iᶜ) =
        noReadLabelMean2DC p p₁ l l₁ g (fun o =>
          (1 - δ) * (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).excess W R μ Iᶜ +
          (δ / 4) * (Absorb.scalePair (outcomeTruncPair τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ) at he
      rw [he]
      have hsingle : ∀ (p' l' : ℕ) [NeZero p'],
          partSingleMean2DC p' l' g (fun P ω =>
            (1 - δ) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) =
          (1 - δ) * (partSingleMean2DC p' l' g (fun P ω =>
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) -
            (R ^ 2 * μ) * partSingleMean2DC p' l' g (fun P ω =>
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
            partSingleMean2DC p' l' g (fun P ω =>
              exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2)) +
          (δ / 4) * partSingleMean2DC p' l' g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) := by
        intro p' l' _
        have hi := fun (P : PartDraw .d2 L p' l') =>
          integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ
        have hi_ex : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
          integrable_part_by_region τ P Z (fun Ω₀ ω =>
            partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * ((Ω₀ ∩ Iᶜ).card : ℝ) / R ^ 2))
            fun Ω₀ => ((integral_partSpinLabelWeight P φ_C).1).mul_const _
        have hrew : (fun (P : PartDraw .d2 L p' l') ω =>
            (1 - δ) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) =
            fun P ω =>
              (1 - δ) * ((Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ -
                (R ^ 2 * μ) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ +
                exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2) +
              (δ / 4) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ := by
          funext P ω
          unfold Pair.excess
          have hΩ : (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).Ω =
              partNoReadRegion τ P Z ω := by
            rw [absorb_scalePair_eq_out, Outside.scalePair_Ω, partTruncPair_Ω]
          rw [hΩ]; rfl
        rw [hrew,
          partSingleMean2D_add (p := p') (l := l') g _ _
            (fun P => ((((hi P).2.2.1.sub (((hi P).1).const_mul (R ^ 2 * μ))).add (hi_ex P)).const_mul (1 - δ)).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))
            (fun P => (((hi P).2.1).const_mul (δ / 4)).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
          partSingleMean2D_scale (p := p') (l := l') g (1 - δ),
          partSingleMean2D_scale (p := p') (l := l') g (δ / 4),
          partSingleMean2D_add (p := p') (l := l') g _ _
            (fun P => ((hi P).2.2.1.sub (((hi P).1).const_mul (R ^ 2 * μ))).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.sub_apply]; ring))
            hi_ex,
          partSingleMean2D_sub (p := p') (l := l') g _ _ (fun P => (hi P).2.2.1)
            (fun P => (((hi P).1).const_mul (R ^ 2 * μ)).congr
              (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
          partSingleMean2D_scale (p := p') (l := l') g (R ^ 2 * μ)]
      unfold noReadLabelMean2DC outcomeTruncPair outcomeRegion
      dsimp only
      rw [hsingle p l, hsingle p₁ l₁]
      ring
    have hmean_add : ∀ F G : Region .d2 L → ℝ,
        π_I.mean (fun I => F I + G I) = π_I.mean F + π_I.mean G := fun F G => by
      unfold Law.mean; simp_rw [mul_add, Finset.sum_add_distrib]
    have hmean_sub : ∀ F G : Region .d2 L → ℝ,
        π_I.mean (fun I => F I - G I) = π_I.mean F - π_I.mean G := fun F G => by
      unfold Law.mean; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hmean_sc : ∀ (c : ℝ) (F : Region .d2 L → ℝ),
        π_I.mean (fun I => c * F I) = c * π_I.mean F := fun c F => by
      unfold Law.mean; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp_rw [hper_I]
    rw [hmean_add, hmean_sc, hmean_sc, hmean_add, hmean_sub, hmean_sc]
  -- Nonnegativity & `α * q_E ≤ H`
  have hq_nn : 0 ≤ q_E := by
    refine Finset.sum_nonneg fun I _ => mul_nonneg (π_I.nonnegative I) ?_
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (pair_q_nonneg_le_2d _ W R Iᶜ).1)
  have hHq : W.α * q_E ≤ H := by
    unfold H q_E
    rw [← π_I.mean_scale]
    refine π_I.mean_le fun I _ => ?_
    have hsm : ∀ (p' l' : ℕ) [NeZero p'],
        W.α * partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) ≤
        partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) := by
      intro p' l' _
      rw [← partSingleMean2D_scale]
      exact partSingleMean2D_mono g _ _
        (fun P => (((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.1).const_mul _).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring))
        (fun P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1)
        (fun P ω => ((Absorb.scalePair _ ψ_r hψ_r).qbar_bounds W R Iᶜ).1)
    unfold noReadLabelMean2DC outcomeTruncPair
    linarith [hsm p l, hsm p₁ l₁]
  have hH_nn : 0 ≤ H := (mul_nonneg hα_pos.le hq_nn).trans hHq
  have hA_nn : 0 ≤ A_vol := by
    refine Finset.sum_nonneg fun I _ => mul_nonneg (π_I.nonnegative I) ?_
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (div_nonneg (mul_nonneg (Sec1.exchangeDensity_pos .d2).le (Nat.cast_nonneg _)) (sq_nonneg R)))
  -- Exact trace split `n_E + loss_ϕ = weightedOccupation ϕ g`
  have htr_split : n_E + loss_ϕ = Absorb.ZCase.weightedOccupation ϕ g := by
    have hsingle_tr : ∀ (p' l' : ℕ) [NeZero p'],
        π_I.mean (fun I => partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) +
        partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ) =
        Absorb.ZCase.weightedOccupation ϕ g := by
      intro p' l' _
      rw [partSingleMean2D_comm_lawMean π_I g _
        (fun I P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).1)]
      have hi1 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have heq : (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) =
            fun ω => ∑ I : Region .d2 L, π_I.weight I *
              (partSpinLabelWeight P φ_C ω *
                (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) := by
          funext ω; unfold Law.mean; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun I _ =>
          ((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).1).const_mul _
      have hi2 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ)
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        integrable_part_by_region τ P Z (fun Ω₀ ω =>
          partSpinLabelWeight P φ_C ω * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Ω₀ᶜ)
          fun Ω₀ => (integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ Ω₀ᶜ).1
      rw [← partSingleMean2D_add g _ _ hi1 hi2]
      have hpt : ∀ (P : PartDraw .d2 L p' l') (ω : CellIndex .d2 p' → Label (Sites .d2 L)),
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ =
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ := by
        intro P ω
        let Ω := partNoReadRegion τ P Z ω
        rw [absorb_scalePair_eq_out, Outside.mean_localTrace_compl π_I, Outside.scalePair_scalePair]
        change (Outside.scalePair (partTruncPair P Ω φ_C ω) ϕ hϕ).localTrace Finset.univ +
          (Outside.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Ωᶜ =
          (Outside.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ
        rw [Outside.scalePair_localTrace, Outside.scalePair_localTrace, Outside.scalePair_localTrace]
        have hdiag : ∀ x : Sites .d2 L,
            ∑ i : Fin 2, ((partTruncPair P Ω φ_C ω).Γ (x, i) (x, i)).re =
              if x ∈ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 := fun x => by
          by_cases hx : x ∈ Ω
          · simp [partTruncPair_Γ_apply, partRawPair_Γ, hx]
          · simp [partTruncPair_Γ_apply, hx]
        simp_rw [hdiag]
        have hc_eq : (∑ x ∈ Ωᶜ, ϕ x ^ 2 * ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re) =
            ∑ x : Sites .d2 L, ϕ x ^ 2 *
              (if x ∉ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0) := by
          simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp
        rw [hc_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ Ω <;> simp [hx]
      have hfun : (fun (P : PartDraw .d2 L p' l') ω =>
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ) =
          fun P ω => (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ := by
        funext P ω; exact hpt P ω
      rw [hfun]
      exact partSingleMean2D_scalePair_rawPair_localTrace_univ ϕ hϕ g
    have hn_eq : n_E = (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p l g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) +
        (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p₁ l₁ g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) := by
      unfold n_E noReadLabelMean2DC outcomeTruncPair Law.mean
      dsimp only
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    rw [hn_eq]
    unfold loss_ϕ noReadLabelMean2DC outcomeRawPair outcomeRegion
    linarith [hsingle_tr p l, hsingle_tr p₁ l₁]
  have hloss_nn : 0 ≤ loss_ϕ := by
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (pair_localTrace_nonneg_le_2d _ _).1)
  have hn_E_nn : 0 ≤ n_E := by
    refine Finset.sum_nonneg fun I _ => mul_nonneg (π_I.nonnegative I) ?_
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
    · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
        (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
          (pair_localTrace_nonneg_le_2d _ _).1)
  have hn_E_le : n_E ≤ M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by
    linarith [htr_split, hloss_nn, hwo_ϕ_le]
  -- Zero-Lipschitz-error `loss_ϕ` bound from `partSingleMean2D_weighted_traceLoss_le`
  have hloss_le : loss_ϕ ≤
      (partLossConst / τ ^ 2) * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) *
        Absorb.ZCase.weightedKinetic .d2 R ϕ g := by
    have h1 := partSingleMean2D_weighted_traceLoss_le D hg hp (by omega) hL_small hτ0 hR ϕ hϕ
    have h2 := partSingleMean2D_weighted_traceLoss_le D hg hp₁ h2l₁ hL_large hτ0 hR ϕ hϕ
    have hk_nn : 0 ≤ Absorb.ZCase.weightedKinetic .d2 R ϕ g := Outside.weightedKinetic_nonneg R ϕ g
    have hcoeff_nn : 0 ≤ partLossConst / τ ^ 2 := by unfold partLossConst; have := Loops.loopConst_pos 2; positivity
    unfold loss_ϕ noReadLabelMean2DC outcomeRawPair outcomeRegion
    dsimp only [φ_C]
    have hsum_le : (1 / 2 : ℝ) * (partLossConst / τ ^ 2 * ((l : ℝ) / R) ^ 2 * Absorb.ZCase.weightedKinetic .d2 R ϕ g) +
        (1 / 2 : ℝ) * (partLossConst / τ ^ 2 * ((l₁ : ℝ) / R) ^ 2 * Absorb.ZCase.weightedKinetic .d2 R ϕ g) ≤
        partLossConst / τ ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ g := by
      have hpos : 0 ≤ partLossConst / τ ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) *
          Absorb.ZCase.weightedKinetic .d2 R ϕ g :=
        mul_nonneg (mul_nonneg hcoeff_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))) hk_nn
      linarith only [hpos]
    linarith only [h1, h2, hsum_le]
  -- Step 1 exterior exchange averaged over `I ~ π_I`
  have hstep1_mean :
      A_vol - step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g -
        singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) := by
    have hper_I : ∀ I : Region .d2 L, 0 < π_I.weight I →
        noReadLabelMean2DC p p₁ l l₁ g (fun o =>
          exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2) -
        step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
        exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2 := by
      intro I hI
      have hs1 := noRead_exterior_exchange_step1_2d hL D hp hp₁ (by omega) h2l₁ hqL
        (by omega) (by omega) hτ0.le (by norm_num : (0 : ℝ) ≤ 10) hR I S₁ S_φ
        (Outside.extNonVoidCubes_subset_nonVoidCubes π_I u)
        (Outside.inter_nonVoidZone_subset_extNonVoidCubes π_I u hI)
        (Absorb.collarBoundary_subset_corners D.divides _)
        (fun x hx => by
          have hz := Exterior.rim_corner D hw hR hshape hI hx
          have he := Whitney.eq_cornerOf_of_mem_cube D.divides
            (Outside.siteCorner_mem_corners D.positive x) (Outside.mem_cube_siteCorner D.positive x)
          rw [he]
          exact Absorb.surfaceCubes_subset_collarBoundary O_r hz)
        (fun z _ => (hshape.1 I hI).2.2.1 z) g
      have hcard_S₁ : (S₁.card : ℝ) * nsq g ≤ Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) :=
        (Absorb.ZCase.card_mul_nsq_le_cubeWeight D hJ g S₁).trans hcw_S₁_le
      have hcard_Sφ : (S_φ.card : ℝ) * nsq g ≤ Absorb.ZCase.cubeWeight D J g S_φ :=
        Absorb.ZCase.card_mul_nsq_le_cubeWeight D hJ g S_φ
      have ht1 : (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) * nsq g ≤
          (2 * δ) * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by
        have h1 : τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ) ≤ 2 * δ := by
          linarith
        calc (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              s₁ ^ 2 * (S₁.card : ℝ) * nsq g
            = (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              s₁ ^ 2 * ((S₁.card : ℝ) * nsq g) := by ring
          _ ≤ (2 * δ) * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 (sq_nonneg s₁)) hcard_S₁
                (mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg g)) (by positivity)
      have ht2 : 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_φ.card : ℝ) * nsq g ≤
          Absorb.ZCase.cubeWeight D J g S_φ := by
        calc 10 * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_φ.card : ℝ) * nsq g
            = (10 * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁) * ((S_φ.card : ℝ) * nsq g) := by ring
          _ ≤ 1 * Absorb.ZCase.cubeWeight D J g S_φ :=
              mul_le_mul hstep1_surf hcard_Sφ (mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg g)) zero_le_one
          _ = Absorb.ZCase.cubeWeight D J g S_φ := one_mul _
      have ht3 : (8 * (L : ℝ) / R ^ 2) * nsq g ≤ ξ * vol .d2 R (Finset.univ : Region .d2 L) := by
        rw [hunit, mul_one]
        have hvol_eq : vol .d2 R (Finset.univ : Region .d2 L) = (L : ℝ) ^ 2 / R ^ 2 := by
          unfold vol
          have hc : (Finset.univ : Region .d2 L).card = L ^ 2 := by
            rw [Finset.card_univ]
            change Fintype.card (Fin 2 → ZMod L) = L ^ 2
            simp [Fintype.card_pi, ZMod.card]
          rw [hc, show Dim.d2.toNat = 2 from rfl]; push_cast; rfl
        rw [hvol_eq]
        have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
        have h1 : 8 * (L : ℝ) / R ^ 2 = (8 / (L : ℝ)) * ((L : ℝ) ^ 2 / R ^ 2) := by
          field_simp [hL0.ne', hR.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_right hvol_xi (by positivity)
      have hst_nn := step1ExConst2D_pos.le
      nlinarith only [hs1, ht1, ht2, ht3, hst_nn]
    have hm := π_I.mean_le hper_I
    unfold A_vol
    have hpull : π_I.mean (fun I =>
        noReadLabelMean2DC p p₁ l l₁ g (fun o =>
          exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2) -
        step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L)) =
        π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
          exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2)) -
        step1ExConst2D * (2 * δ) * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) -
        step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) := by
      unfold Law.mean
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, π_I.total, one_mul]
    rwa [hpull] at hm
  -- Step 2 many-body kinetic cutoff + absorbing `(R² m) * loss_ϕ`
  let K_phi := Absorb.ZCase.weightedKinetic .d2 R ϕ g
  let K_tilde := Absorb.ZCase.weightedKinetic .d2 R ψt_r g
  have hK_phi_nn : 0 ≤ K_phi := Outside.weightedKinetic_nonneg R ϕ g
  let C_kin_S2 : ℝ := (1800 / 2 + 2 * 1800 ^ 2 + 4 * 4 ^ 2) * M_occ
  have h2_kin :
      (1 - 3 * δ') * K_phi + K_tilde - C_kin_S2 * Absorb.ZCase.cubeWeight D J g S₂ ≤
      π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ := by
    have hk0 := Outside.mean_kineticTouching_ge_cutoffs π_I R hR hs₁_pos (by linarith : (0 : ℝ) ≤ 2 * δ')
      (C_φ := 1800) (C_ψ := 4) (by norm_num) (by norm_num) ψ_r ψt_r
      (Absorb.psiHot_sq_add_psiTildeHot_sq q Ur) hsup S₂_reg
      (fun x hx y hadj => (hprofile x hx).1 y hadj)
      (fun x _ y hadj => by rw [hs₁R]; exact (hφ_lip x y hadj).trans (div_le_div_of_nonneg_right (by norm_num) hq0.le))
      (fun x _ => by rw [hs₁R]; exact (hφ_lap x).trans (div_le_div_of_nonneg_right (by norm_num [Dim.toNat]) (sq_nonneg _)))
      (fun _ _ _ hadj => by rw [hs₁R]; exact Absorb.psiHot_lipschitz D.positive Ur hadj.symm) g
    have hd2 : Dim.d2.toReal = 2 := rfl
    rw [hd2] at hk0
    have hS₂_err : ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) * occupation .d2 S₂_reg g ≤
        C_kin_S2 * Absorb.ZCase.cubeWeight D J g S₂ := by
      calc ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) * occupation .d2 S₂_reg g
          ≤ ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) *
              (M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₂) :=
            mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
        _ = C_kin_S2 * Absorb.ZCase.cubeWeight D J g S₂ := by
            dsimp only [C_kin_S2]; field_simp [hs₁_pos.ne']; ring
    have hm_abs : |R ^ 2 * m| ≤ kappaConst .d2 + 2 := by
      have h1 := abs_sub_abs_le_abs_sub (R ^ 2 * m) (R ^ 2 * μ)
      linarith [hslope_diff, hμ_bd, hδ'1]
    have hmloss : (R ^ 2 * m) * loss_ϕ ≤ δ' * K_phi := by
      have h1 : (R ^ 2 * m) * loss_ϕ ≤ (kappaConst .d2 + 2) * loss_ϕ :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hm_abs) hloss_nn
      have h2 : (kappaConst .d2 + 2) * loss_ϕ ≤
          ((kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
            (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2)) * K_phi := by
        have hm := mul_le_mul_of_nonneg_left hloss_le (by linarith [Sec1.kappaConst_pos .d2] : 0 ≤ kappaConst .d2 + 2)
        have heq : (kappaConst .d2 + 2) *
            ((partLossConst / τ ^ 2) * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) * K_phi) =
          ((kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
            (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2)) * K_phi := by ring
        rwa [heq] at hm
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hchem_loss hK_phi_nn))
    have hk0' : (1 - 2 * δ') * K_phi + K_tilde -
        ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) * occupation .d2 S₂_reg g ≤
        π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) := hk0
    linarith only [hk0', hS₂_err, hmloss]
  -- Step 2 `(7.8)` + Step 3c truncation + Step 3 halves `(7.9)`
  let D_phi := D_chiC p₁ l₁ W R ϕ hϕ g
  let Q_star_raw := noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeRawPair φ_C o) ϕ hϕ).qbar W R Finset.univ)
  let C_qbar_S2 : ℝ := 901 * M_occ
  have hstep3_comb :
      (1 - 6 * δ') * H + (1 / 2 : ℝ) * D_phi -
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) -
        C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ ≤
      (1 + 3 * δ') * K_phi := by
    -- 2a: `qbar_exterior_section8_2d` averaged over `PartDraw` & `50/50`
    have hq_ext_single : ∀ (p' l' : ℕ) [NeZero p'],
        π_I.mean (fun I => partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) -
        C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ ≤
        (1 + δ' / (2 * W.α)) * partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) := by
      intro p' l' _
      rw [partSingleMean2D_comm_lawMean π_I g _
        (fun I P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1)]
      have hcoef_le : 900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ)) ≤
          901 / s₁ ^ 2 := by
        have h1 : ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ)) =
            ((728 ^ 3 / δ' ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ))) / s₁ ^ 2 := by ring
        rw [h1]
        have h2 := div_le_div_of_nonneg_right hsec8_stop (sq_nonneg s₁)
        linarith [show 900 / s₁ ^ 2 + 1 / s₁ ^ 2 = 901 / s₁ ^ 2 by ring]
      have hpt : ∀ (P : PartDraw .d2 L p' l') (ω : CellIndex .d2 p' → Label (Sites .d2 L)),
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) ≤
          (1 + δ' / (2 * W.α)) *
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ +
          (901 / s₁ ^ 2) * (partRawPair P φ_C ω).localTrace S₂_reg := by
        intro P ω
        have hq8 := OutsideCut2D.qbar_exterior_section8_2d (q := q) (m := p) (l := l) hL3 hq O_r
          (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r W hα_pos hR hδ'0 S₂_reg
          (fun x hx a t ht => (hprofile x hx).2 a t ht)
        have htr_le : (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω).localTrace S₂_reg ≤
            (partRawPair P φ_C ω).localTrace S₂_reg := by
          unfold Pair.localTrace
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_
          rw [partTruncPair_Γ_apply, partRawPair_Γ]
          split_ifs
          · exact le_rfl
          · simp only [Complex.zero_re]
            have hnn := (Complex.nonneg_iff.mp ((partRawPair P φ_C ω).positive.diag_nonneg (i := (x, i)))).1
            rwa [partRawPair_Γ] at hnn
        have hq8' : π_I.mean (fun I =>
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) -
            (900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ))) *
              (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω).localTrace S₂_reg ≤
            (1 + δ' / (2 * W.α)) *
              (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ := hq8
        have htr_nn := (pair_localTrace_nonneg_le_2d (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) S₂_reg).1
        have h1 := mul_le_mul_of_nonneg_right hcoef_le htr_nn
        have h2 := mul_le_mul_of_nonneg_left htr_le (show 0 ≤ 901 / s₁ ^ 2 by positivity)
        linarith only [hq8', h1, h2]
      have hi_lhs : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have heq : (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) =
            fun ω => ∑ I : Region .d2 L, π_I.weight I *
              (partSpinLabelWeight P φ_C ω *
                (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) := by
          funext ω; unfold Law.mean; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun I _ =>
          ((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1).const_mul _
      have hi_rhs1 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            ((1 + δ' / (2 * W.α)) * (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        (((integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ϕ hϕ W R μ Finset.univ).2.2.1).const_mul (1 + δ' / (2 * W.α))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
      have hi_rhs2 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            ((901 / s₁ ^ 2) * (partRawPair P φ_C ω).localTrace S₂_reg))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have h1_mem : ∀ x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
        have h1 := ((integrable_part_scalePair_rawPair_all P φ_C (fun _ => 1) h1_mem W R 0 S₂_reg).1).const_mul (901 / s₁ ^ 2)
        refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
        simp only [one_pow, one_mul, Pair.localTrace]; ring
      have hm := partSingleMean2D_mono g _ _ hi_lhs
        (fun P => ((hi_rhs1 P).add (hi_rhs2 P)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring)) hpt
      rw [partSingleMean2D_add g _ _ hi_rhs1 hi_rhs2, partSingleMean2D_scale, partSingleMean2D_scale,
        partSingleMean2D_rawPair_localTrace S₂_reg g] at hm
      have hS2_le : (901 / s₁ ^ 2) * occupation .d2 S₂_reg g ≤ C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ := by
        calc (901 / s₁ ^ 2) * occupation .d2 S₂_reg g
            ≤ (901 / s₁ ^ 2) * (M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g S₂) :=
              mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
          _ = C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ := by dsimp only [C_qbar_S2]; field_simp [hs₁_pos.ne']
      linarith only [hm, hS2_le]
    -- 2b: Step 3c truncation on each cell size
    have htrunc_single : ∀ (p' l' : ℕ) [NeZero p'],
        partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) ≤
        (1 + δ') * partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ) := by
      intro p' l' _
      have hi1 : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          ((1 + δ') * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        (((integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ Finset.univ).2.2.1).const_mul (1 + δ')).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
      have hi2 : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
            (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        ((integrable_part_by_region τ P Z (fun Ω₀ ω =>
          partSpinLabelWeight P φ_C ω * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Ω₀ᶜ)
          fun Ω₀ => (integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ Ω₀ᶜ).1).const_mul
            (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
      have hm := partSingleMean2D_mono g _ _
        (fun P => (integrable_part_scalePair_noReadTrunc_all τ P Z φ_C ϕ hϕ W R μ Finset.univ).2.2.1)
        (fun P => ((hi1 P).add (hi2 P)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
        (fun P ω => qbar_scalePair_partTruncPair_le_partRawPair_2d W R hδ'0 P _ φ_C ω ϕ hϕ)
      rwa [partSingleMean2D_add g _ _ hi1 hi2, partSingleMean2D_scale, partSingleMean2D_scale] at hm
    -- Combine 2a + 2b on the 50/50 mixture
    have hH_split : H = (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p l g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) +
        (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p₁ l₁ g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) := by
      unfold H noReadLabelMean2DC outcomeTruncPair Law.mean
      dsimp only
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    have hloss_Ws : 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_ϕ ≤ δ' * K_phi := by
      have hWs0 : (0 : ℝ) < W.s := Nat.cast_pos.mpr W.first
      have hcancel : (R / (W.s : ℝ)) ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) =
          ((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2 := by
        field_simp [hR.ne', hWs0.ne']
      calc 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_ϕ
          ≤ 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
              ((partLossConst / τ ^ 2) * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) * K_phi) :=
            mul_le_mul_of_nonneg_left hloss_le (by positivity)
        _ = (8 * (1 + 1 / δ') * (partLossConst / τ ^ 2) *
              (((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2)) * K_phi := by
            rw [← hcancel]; ring
        _ ≤ δ' * K_phi := mul_le_mul_of_nonneg_right htrunc_small hK_phi_nn
    have hH_le_raw : H - C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ ≤
        (1 + δ' / (2 * W.α)) * ((1 + δ') * Q_star_raw + δ' * K_phi) := by
      have h1 := hq_ext_single p l
      have h2 := hq_ext_single p₁ l₁
      have ht1 := htrunc_single p l
      have ht2 := htrunc_single p₁ l₁
      have hfac : 0 ≤ 1 + δ' / (2 * W.α) := by positivity
      have htr_avg : (1 / 2 : ℝ) * partSingleMean2DC p l g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
          (1 / 2 : ℝ) * partSingleMean2DC p₁ l₁ g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) ≤
          (1 + δ') * Q_star_raw + δ' * K_phi := by
        unfold Q_star_raw noReadLabelMean2DC outcomeRawPair
        dsimp only
        have hloss_expand : 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_ϕ =
            (1 / 2 : ℝ) * (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2DC p l g (fun P ω =>
              (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ)) +
            (1 / 2 : ℝ) * (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2DC p₁ l₁ g (fun P ω =>
              (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (partNoReadRegion τ P Z ω)ᶜ)) := by
          unfold loss_ϕ noReadLabelMean2DC outcomeRawPair outcomeRegion; dsimp only; ring
        linarith only [ht1, ht2, hloss_Ws, hloss_expand]
      nlinarith only [hH_split, h1, h2, htr_avg, hfac]
    -- Convert `(1 + δ' / (2 * W.α)) * (1 + δ') ≤ 1 + 4 * δ'` and divide
    have hQ_raw_nn : 0 ≤ Q_star_raw := by
      refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_) <;>
      · exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
          (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P φ_C ω)
            (pair_qbar_nonneg_le_2d _ W R Finset.univ).1)
    have hα_third : (1 / 3 : ℝ) ≤ W.α := by
      have h0466 : (0.466 : ℝ) ≤ W.α := hα_lo
      linarith only [h0466]
    have h2α : δ' / (2 * W.α) ≤ (3 / 2 : ℝ) * δ' := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hα_third, hδ'0]
    have hδ'_sm : δ' ≤ 1 / 200 := by dsimp only [δ']; linarith only [hδ_half]
    have hprod_le : (1 + δ' / (2 * W.α)) * (1 + δ') ≤ 1 + 4 * δ' := by
      nlinarith only [h2α, hδ'0, hδ'_sm]
    have hcoef_K : (1 + δ' / (2 * W.α)) * δ' ≤ 2 * δ' := by
      nlinarith only [h2α, hδ'0, hδ'_sm]
    have hH_le_lin : H - C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ ≤
        (1 + 4 * δ') * Q_star_raw + 2 * δ' * K_phi := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le hQ_raw_nn
      have h2 := mul_le_mul_of_nonneg_right hcoef_K hK_phi_nn
      linarith only [hH_le_raw, h1, h2,
        show (1 + δ' / (2 * W.α)) * ((1 + δ') * Q_star_raw + δ' * K_phi) =
          (1 + δ' / (2 * W.α)) * (1 + δ') * Q_star_raw + (1 + δ' / (2 * W.α)) * δ' * K_phi by ring]
    have h14_pos : 0 < 1 + 4 * δ' := by linarith only [hδ'0]
    have hH_div : (1 - 6 * δ') * H - C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ ≤
        Q_star_raw + 2 * δ' * K_phi := by
      have hinv1 : 1 - 6 * δ' ≤ 1 / (1 + 4 * δ') := by
        rw [le_div_iff₀ h14_pos]; nlinarith only [hδ'0, hδ'_sm]
      have hinv2 : 1 / (1 + 4 * δ') ≤ 1 := div_le_one_of_le₀ (by linarith only [hδ'0]) h14_pos.le
      have hm := mul_le_mul_of_nonneg_left hH_le_lin (show 0 ≤ 1 / (1 + 4 * δ') by positivity)
      have hcancel : 1 / (1 + 4 * δ') * ((1 + 4 * δ') * Q_star_raw + 2 * δ' * K_phi) =
          Q_star_raw + (1 / (1 + 4 * δ')) * (2 * δ' * K_phi) := by field_simp [h14_pos.ne']
      rw [hcancel] at hm
      have hS2_nn : 0 ≤ C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂ :=
        mul_nonneg (by positivity) (Absorb.ZCase.cubeWeight_nonneg D hJ g S₂)
      have hm1 := mul_le_mul_of_nonneg_right hinv1 hH_nn
      have hm2 := mul_le_mul_of_nonneg_right hinv2 hS2_nn
      have hm3 := mul_le_mul_of_nonneg_right hinv2 (show 0 ≤ 2 * δ' * K_phi by positivity)
      linarith only [hm, hm1, hm2, hm3,
        show 1 / (1 + 4 * δ') * (H - C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂) =
          1 / (1 + 4 * δ') * H - 1 / (1 + 4 * δ') * (C_qbar_S2 * Absorb.ZCase.cubeWeight D J g S₂) by ring]
    -- 2c: Step 3 halves `(7.9)` using `h31_small` on `ϕ`
    have h31_ϕ := h31_small ϕ hϕ (fun x y hadj => (hϕ_lip x y hadj).trans
      (div_le_div_of_nonneg_right (by norm_num) hq0.le))
    have hsmall_bd : partSingleMean2DC p l g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) -
        (2 * M_occ) * δ' * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) ≤
        (1 + δ') * K_phi := by
      unfold D_chiC at h31_ϕ
      rw [Absorb.ZCase.kinetic_eq] at h31_ϕ
      have hocc_sum : Absorb.ZCase.weightedOccupation ϕ g +
          s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R A_supp) g ≤
          2 * M_occ * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) := by
        linarith only [hwo_ϕ_le, hth_ϕ_le]
      have hm := mul_le_mul_of_nonneg_left hocc_sum hδ'0.le
      dsimp only [K_phi, φ_C, A_supp, δ', s₁] at *
      linarith only [h31_ϕ, hm]
    have hhalves := Reduction2D.step3_halves_inequality
      (Q_large := partSingleMean2DC p₁ l₁ g (fun P₁ ω₁ =>
        (Absorb.scalePair (partRawPair P₁ φ_C ω₁) ϕ hϕ).qbar W R Finset.univ))
      hδ'0.le hK_phi_nn hsmall_bd
    have hQ_eq : (1 / 2 : ℝ) * partSingleMean2DC p l g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
        (1 / 2 : ℝ) * partSingleMean2DC p₁ l₁ g (fun P₁ ω₁ =>
          (Absorb.scalePair (partRawPair P₁ φ_C ω₁) ϕ hϕ).qbar W R Finset.univ) = Q_star_raw := rfl
    have hD_eq : K_phi - partSingleMean2DC p₁ l₁ g (fun P₁ ω₁ =>
          (Absorb.scalePair (partRawPair P₁ φ_C ω₁) ϕ hϕ).qbar W R Finset.univ) = D_phi := rfl
    dsimp only at hhalves
    rw [hQ_eq, hD_eq] at hhalves
    have hδ_dom : (2 * M_occ / 2) * δ' * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) ≤
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) := by
      have hnn : 0 ≤ s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by positivity
      have hcoef : (2 * M_occ / 2) * δ' ≤ (2 * M_occ) * δ := by
        dsimp only [δ']; nlinarith only [hM_occ_pos, hδ0]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hH_div, hhalves, hδ_dom]
  -- Step 4 excess gain `(7.10)` using `step4_excess_gain_part_2d` + `h31_large` + `eligibleCubes_S3_occupation_le`
  let A_ex := eligibleCubes L q M R C₂ u g r
  have hstep4_gain :
      (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q -
        (3 * δ') * K_phi -
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) -
        C_red3_2D * ((M : ℝ) ^ 2 * D.complexPayment J u g) ≤
      D_phi := by
    have hA_cor := eligibleCubes_subset_corners (L := L) (q := q) (M := M) R C₂ u g r
    have hgain := step4_excess_gain_part_2d (p₁ := p₁) (l₁ := l₁) D hL14q W hα_pos.le hα_hi
      hWstop_q hR hδ'0.le hδ'1 hA_cor ϕ hϕ
      (fun Q hQ x hx => eligibleCubes_phi_psi_eq_one D hr (fun I hi => (hloc I hi).1) hQ hx)
      g (C_n := 2 * M_occ) (n_φ := s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u))
      (fun A' hA' hsep7 => by
        let χ_rem := partStep4Chi q A' none
        let hrem : ∀ x, ϕ x * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
          ⟨mul_nonneg (hϕ x).1 (partStep4Chi_mem_Icc q A' none x).1,
           (mul_le_of_le_one_right (hϕ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hϕ x).2⟩
        have hlip_rem : ∀ x y : Sites .d2 L, (torusGraph 2 L).Adj x y →
            |ϕ x * χ_rem x - ϕ y * χ_rem y| ≤ 1810 / (q : ℝ) := by
          intro x y hadj
          have h1 := hϕ_lip x y hadj
          have h2 := partStep4Chi_none_lipschitz D (hA'.trans hA_cor) hsep7 hadj
          have hdec : ϕ x * χ_rem x - ϕ y * χ_rem y =
              (ϕ x - ϕ y) * χ_rem x + ϕ y * (χ_rem x - χ_rem y) := by ring
          rw [hdec]
          calc |(ϕ x - ϕ y) * χ_rem x + ϕ y * (χ_rem x - χ_rem y)|
              ≤ |(ϕ x - ϕ y) * χ_rem x| + |ϕ y * (χ_rem x - χ_rem y)| := abs_add_le _ _
            _ = |ϕ x - ϕ y| * |χ_rem x| + |ϕ y| * |χ_rem x - χ_rem y| := by rw [abs_mul, abs_mul]
            _ ≤ (1804 / (q : ℝ)) * 1 + 1 * (3 / (q : ℝ)) := add_le_add
                (mul_le_mul h1 (by rw [abs_of_nonneg (partStep4Chi_mem_Icc q A' none x).1]; exact (partStep4Chi_mem_Icc q A' none x).2)
                  (abs_nonneg _) (by positivity))
                (mul_le_mul (by rw [abs_of_nonneg (hϕ y).1]; exact (hϕ y).2) h2 (abs_nonneg _) zero_le_one)
            _ ≤ 1810 / (q : ℝ) := by
                have : 1804 / (q : ℝ) * 1 + 1 * (3 / (q : ℝ)) = 1807 / (q : ℝ) := by ring
                rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hq0.le
        have h31 := h31_large (fun x => ϕ x * χ_rem x) hrem hlip_rem
        have hsupp_sub : (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0) ⊆ A_supp := by
          intro x hx
          have hnz : ϕ x * χ_rem x ≠ 0 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, left_ne_zero_of_mul hnz⟩
        have hwo_rem : Absorb.ZCase.weightedOccupation (fun x => ϕ x * χ_rem x) g ≤
            M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by
          refine (Finset.sum_le_sum fun x _ => ?_).trans hwo_ϕ_le
          have hχ1 : χ_rem x ^ 2 ≤ 1 := by
            have hmem := partStep4Chi_mem_Icc q A' none x
            nlinarith only [hmem.1, hmem.2]
          have h1 : (ϕ x * χ_rem x) ^ 2 ≤ ϕ x ^ 2 := by
            rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hχ1
          exact mul_le_mul_of_nonneg_right h1 (Absorb.ZCase.siteOccupation_nonneg x g)
        have hth_rem : s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R
            (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0)) g ≤
            M_occ * s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by
          have hsub_th : thicken .d2 R (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0) ⊆
              thicken .d2 R A_supp := by
            intro z hz
            obtain ⟨_, w, hw, hzw⟩ := Finset.mem_filter.mp hz
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, w, hsupp_sub hw, hzw⟩
          have hocc_mono : occupation .d2 (thicken .d2 R
              (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0)) g ≤
              occupation .d2 (thicken .d2 R A_supp) g := by
            unfold occupation
            exact Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hsub_th))) (sq_nonneg _)
          exact (mul_le_mul_of_nonneg_left hocc_mono (sq_nonneg _)).trans hth_ϕ_le
        have hsum_rem : Absorb.ZCase.weightedOccupation (fun x => ϕ x * χ_rem x) g +
            s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R
              (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0)) g ≤
            2 * M_occ * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) := by
          linarith only [hwo_rem, hth_rem]
        have hm := mul_le_mul_of_nonneg_left hsum_rem hδ'0.le
        dsimp only [δ'] at h31 hm ⊢
        linarith only [h31, hm])
    have hS3_occ := eligibleCubes_S3_occupation_le (C₂ := C₂) D hJ hRJ hb1 hg hM hrM
    have hS3_mul : (352 / s₁ ^ 2) * occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g ≤
        C_red3_2D * ((M : ℝ) ^ 2 * D.complexPayment J u g) := by
      have hm := mul_le_mul_of_nonneg_left hS3_occ (by norm_num : (0 : ℝ) ≤ 352)
      dsimp only [C_red3_2D]
      linarith only [hm, show 352 * ((1 / s₁ ^ 2) * occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g) =
        (352 / s₁ ^ 2) * occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g by ring,
        show 352 * (144 * rhoStarConst .d2 * (M : ℝ) ^ 2 * D.complexPayment J u g) =
        352 * (144 * rhoStarConst .d2) * ((M : ℝ) ^ 2 * D.complexPayment J u g) by ring]
    have hδ_dom : (2 * M_occ * δ') * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) ≤
        (2 * M_occ) * δ * (s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)) := by
      have hnn : 0 ≤ s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u) := by positivity
      have hcoef : 2 * M_occ * δ' ≤ (2 * M_occ) * δ := by
        dsimp only [δ']; nlinarith only [hM_occ_pos, hδ0]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hgain, hS3_mul, hδ_dom, mul_nonneg hδ'0.le hK_phi_nn]
  -- Step 5: Assemble via `Reduction2D.prop_7_2_reduction2_assembly`!
  let S1_val := s₁ ^ 2 * Absorb.ZCase.cubeWeight D J g (active .d2 L q M u)
  let S2_val := Absorb.ZCase.cubeWeight D J g S₂
  let S3_val := (M : ℝ) ^ 2 * D.complexPayment J u g
  let C_s1 : ℝ := (2 + (kappaConst .d2 + 1)) * M_occ
  let C_s2 : ℝ := C_kin_S2 + C_qbar_S2
  let C_ex : ℝ := 2 * step1ExConst2D + M_occ
  have hS1_nn : 0 ≤ S1_val := by dsimp only [S1_val]; positivity
  have hS2_nn : 0 ≤ S2_val := Absorb.ZCase.cubeWeight_nonneg D hJ g S₂
  have hS3_nn : 0 ≤ S3_val := mul_nonneg (sq_nonneg _) (D.complexPayment_nonneg hJ u g)
  have hCs1_nn : 0 ≤ C_s1 := by
    dsimp only [C_s1]
    have hκ := Sec1.kappaConst_pos .d2
    positivity
  have hCs2_nn : 0 ≤ C_s2 := by dsimp only [C_s2, C_kin_S2, C_qbar_S2]; positivity
  have hC3_nn : 0 ≤ C_red3_2D := by dsimp only [C_red3_2D]; linarith [Sec1.rhoStarConst_pos .d2]
  have hn_E_le_S1 : n_E ≤ M_occ * S1_val := by
    dsimp only [S1_val]; rw [← mul_assoc]; exact hn_E_le
  have hkn : (R ^ 2 * μ) * n_E ≤ C_s1 * S1_val := by
    have h1 : (R ^ 2 * μ) * n_E ≤ (kappaConst .d2 + 1) * n_E :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hμ_bd) hn_E_nn
    have h2 : (kappaConst .d2 + 1) * n_E ≤ (kappaConst .d2 + 1) * (M_occ * S1_val) :=
      mul_le_mul_of_nonneg_left hn_E_le_S1 (by linarith [Sec1.kappaConst_pos .d2])
    have h3 : (kappaConst .d2 + 1) * (M_occ * S1_val) ≤ C_s1 * S1_val := by
      have hcoef : (kappaConst .d2 + 1) * M_occ ≤ C_s1 := by
        dsimp only [C_s1]; linarith only [hM_occ_pos]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef hS1_nn
    exact h1.trans (h2.trans h3)
  -- Grand energy decomposition `hGE`
  let G_E' := π_I.mean (fun I => Flex.activeExterior .d2 R (R ^ 2 * m) Iᶜ (Outside.nonVoidZone .d2 L q u) g) +
    step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ + ξ * vol .d2 R (Finset.univ : Region .d2 L)
  have hGE_rel :
      (π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ) +
        A_vol - (R ^ 2 * μ) * n_E - (R ^ 2 * m) * Absorb.ZCase.weightedOccupation ψt_r g -
        C_ex * δ * S1_val ≤ G_E' := by
    have hocc_split := Outside.mean_occupation_split π_I ψ_r ψt_r
      (Absorb.psiHot_sq_add_psiTildeHot_sq q Ur) hsup g
    have hgrand_exp : π_I.mean (fun I => Flex.activeExterior .d2 R (R ^ 2 * m) Iᶜ (Outside.nonVoidZone .d2 L q u) g) =
        π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
        π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g -
          singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
        (R ^ 2 * m) * (n_E + loss_ϕ) - (R ^ 2 * m) * Absorb.ZCase.weightedOccupation ψt_r g := by
      have hI_eq : ∀ I : Region .d2 L, Flex.activeExterior .d2 R (R ^ 2 * m) Iᶜ (Outside.nonVoidZone .d2 L q u) g =
          R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
          (R ^ 2 * m) * occupation .d2 Iᶜ g := fun I => by
        change R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2 -
          (R ^ 2 * m) * occupation .d2 Iᶜ g = _
        ring
      simp_rw [hI_eq]
      have hlin : π_I.mean (fun I =>
          R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
          (R ^ 2 * m) * occupation .d2 Iᶜ g) =
          π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
          π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
          (R ^ 2 * m) * π_I.mean (fun I => occupation .d2 Iᶜ g) := by
        unfold Law.mean
        have hterm : ∀ I : Region .d2 L,
            π_I.weight I * (R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
              (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
              (R ^ 2 * m) * occupation .d2 Iᶜ g) =
            π_I.weight I * (R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
            π_I.weight I * (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
            (R ^ 2 * m) * (π_I.weight I * occupation .d2 Iᶜ g) := fun I => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hϕ_occ : Outside.weightedOccupation (fun x => Outside.extProfile π_I x * ψ_r x) g =
          n_E + loss_ϕ := htr_split.symm
      have hψt_occ : Outside.weightedOccupation ψt_r g = Absorb.ZCase.weightedOccupation ψt_r g := rfl
      rw [hlin, hocc_split, hϕ_occ, hψt_occ]
      ring
    have hslope_err : (R ^ 2 * m - R ^ 2 * μ) * n_E ≤ M_occ * δ * S1_val := by
      have h1 : (R ^ 2 * m - R ^ 2 * μ) * n_E ≤ δ' * n_E :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hslope_diff) hn_E_nn
      have h2 : δ' * n_E ≤ δ' * (M_occ * S1_val) :=
        mul_le_mul_of_nonneg_left hn_E_le_S1 hδ'0.le
      have hδ'_le : δ' ≤ δ := by dsimp only [δ']; linarith only [hδ0]
      have h3 : δ' * (M_occ * S1_val) ≤ δ * (M_occ * S1_val) :=
        mul_le_mul_of_nonneg_right hδ'_le (mul_nonneg hM_occ_pos.le hS1_nn)
      linarith only [h1, h2, h3, show δ * (M_occ * S1_val) = M_occ * δ * S1_val by ring]
    have hstep1_S1 : A_vol - 2 * step1ExConst2D * δ * S1_val -
        step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ -
        ξ * vol .d2 R (Finset.univ : Region .d2 L) ≤
        π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g -
          singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) := by
      dsimp only [S1_val]
      linarith only [hstep1_mean]
    have hGE_def : G_E' = π_I.mean (fun I => Flex.activeExterior .d2 R (R ^ 2 * m) Iᶜ (Outside.nonVoidZone .d2 L q u) g) +
        step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ +
        ξ * vol .d2 R (Finset.univ : Region .d2 L) := rfl
    have hCex_def : C_ex * δ * S1_val = 2 * step1ExConst2D * δ * S1_val + M_occ * δ * S1_val := by
      dsimp only [C_ex]; ring
    linarith only [hgrand_exp, hstep1_S1, hslope_err, hGE_def, hCex_def]
  have hsumA_nn : 0 ≤ (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun Q _ => D_pos_physC_nonneg p₁ l₁ q W R g Q)
  have hstep3_weak :
      (1 - 2 * (3 * δ')) * H + (1 / 2 : ℝ) * D_phi - C_s1 * δ * S1_val - C_s2 * S2_val ≤
      (1 + 3 * δ') * K_phi := by
    have h1 : (2 * M_occ) * δ * S1_val ≤ C_s1 * δ * S1_val := by
      have hcoef : 2 * M_occ ≤ C_s1 := by
        dsimp only [C_s1]; have hκ := Sec1.kappaConst_pos .d2; nlinarith only [hκ, hM_occ_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ0.le) hS1_nn
    have h2 : C_qbar_S2 * S2_val ≤ C_s2 * S2_val := by
      have hcoef : C_qbar_S2 ≤ C_s2 := by
        dsimp only [C_s2, C_kin_S2]; linarith only [hM_occ_pos]
      exact mul_le_mul_of_nonneg_right hcoef hS2_nn
    linarith only [hstep3_comb, h1, h2]
  have hstep4_weak :
      (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q - (3 * δ') * K_phi -
        C_s1 * δ * S1_val - C_red3_2D * S3_val ≤ D_phi := by
    have h1 : (2 * M_occ) * δ * S1_val ≤ C_s1 * δ * S1_val := by
      have hcoef : 2 * M_occ ≤ C_s1 := by
        dsimp only [C_s1]; have hκ := Sec1.kappaConst_pos .d2; nlinarith only [hκ, hM_occ_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ0.le) hS1_nn
    linarith only [hstep4_gain, h1]
  have hcut_k_weak :
      (1 - 3 * δ') * K_phi + K_tilde - C_s2 * S2_val ≤
      π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ := by
    have h1 : C_kin_S2 * S2_val ≤ C_s2 * S2_val := by
      have hcoef : C_kin_S2 ≤ C_s2 := by
        dsimp only [C_s2, C_qbar_S2]; linarith only [hM_occ_pos]
      exact mul_le_mul_of_nonneg_right hcoef hS2_nn
    linarith only [h2_kin, h1]
  have hasm := Reduction2D.prop_7_2_reduction2_assembly
    (α := W.α) (δ := δ) (δ' := 3 * δ') (C_cut := 2) (c_cls := 1 / 441)
    (C₃ := C_red3_2D) (C_ex := C_ex) (C_s1 := C_s1) (C_s2 := C_s2)
    (κ_R := R ^ 2 * μ) (m := R ^ 2 * m)
    (kE := π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (R ^ 2 * m) * loss_ϕ)
    (K_phi := K_phi) (K_tilde := K_tilde) (H := H) (q_E := q_E) (D_phi := D_phi)
    (sum_A := ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q)
    (n_tilde := Absorb.ZCase.weightedOccupation ψt_r g) (n_E := n_E) (A_vol := A_vol)
    (G_E := G_E') (S1 := S1_val) (S2 := S2_val) (S3 := S3_val)
    hα_lo hδ0 hδ_half (by positivity) (by dsimp only [δ']; linarith)
    (by norm_num) (by dsimp only [δ']; linarith)
    hK_phi_nn hq_nn hHq hH_nn hA_nn hS1_nn hS2_nn hS3_nn hsumA_nn hCs1_nn hCs2_nn hC3_nn
    hcut_k_weak hstep3_weak hstep4_weak hGE_rel hkn
  -- Match constants `(C_ex + 3 * C_s1) ≤ C_red1_2D`, `2 * C_s2 + step1ExConst2D ≤ C_red2_2D`, `(1/441)/4 = c_D_2D`
  have hC1_le : C_ex + 3 * C_s1 ≤ C_red1_2D := by
    dsimp only [C_ex, C_s1, C_red1_2D, M_occ]
    have hρ := Sec1.rhoStarConst_pos .d2
    have hκ := Sec1.kappaConst_pos .d2
    have hst := step1ExConst2D_pos
    nlinarith only [hρ, hκ, hst]
  have hC2_le : 2 * C_s2 * S2_val + step1ExConst2D * Absorb.ZCase.cubeWeight D J g S_φ ≤
      C_red2_2D * Absorb.ZCase.cubeWeight D J g S_φ + C_red2_2D * Absorb.ZCase.cubeWeight D J g S_ψ := by
    have hun := Absorb.ZCase.weight_union D hJ g S_φ S_ψ
    have hSφ_nn := Absorb.ZCase.cubeWeight_nonneg D hJ g S_φ
    have hSψ_nn := Absorb.ZCase.cubeWeight_nonneg D hJ g S_ψ
    have h2Cs2 : 2 * C_s2 = 2 * ((1800 / 2 + 2 * 1800 ^ 2 + 4 * 4 ^ 2 + 901) * (4 * rhoStarConst .d2)) := by
      dsimp only [C_s2, C_kin_S2, C_qbar_S2, M_occ]; ring
    dsimp only [S2_val, S₂, C_red2_2D]
    have hst := step1ExConst2D_pos.le
    nlinarith only [hun, h2Cs2, hSφ_nn, hSψ_nn, hCs2_nn, hst]
  have hcD_eq : (1 / 441 : ℝ) / 4 = c_D_2D := by norm_num [c_D_2D]
  have hS1_dom : (C_ex + 3 * C_s1) * δ * S1_val ≤ C_red1_2D * δ * S1_val :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1_le hδ0.le) hS1_nn
  rw [hX_eq]
  rw [hcD_eq] at hasm
  dsimp only [G_E', S1_val, S3_val, K_tilde, A_ex, ψt_r] at hasm hS1_dom ⊢
  linarith only [hasm, hS1_dom, hC2_le]

end FiniteReduction2D

end SquareTJ.PlanarZ
