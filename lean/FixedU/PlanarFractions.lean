-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Reference estimates for scalar complex states, adapted from SquareTJ.GlueHelpers2D.
module

public import FixedU.PlanarCov
public import FixedU.PlanarFinite
public import WeakExchange.AbsorbBudget
public import WeakExchange.ManyCollar
public import WeakExchange.PressureLimit
public import WeakExchange.CellSurface
import all FixedU.PlanarMaster
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ

open Filter Topology MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D

open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

section GlobalNuBounds
variable {L : ℕ} [NeZero L]
lemma nuBad2DC_le_of_per_shift {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hR : 0 < R) (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    {τ η B_bad : ℝ} (Φ : CWave .d2 L)
    (hshift : ∀ a : Sites .d2 L,
      partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (translateWaveC a Φ) ω) Finset.univ) ≤
        B_bad * vol .d2 R (Finset.univ : Region .d2 L)) :
    nuBad2DC p l q K τ η Φ ≤ B_bad := by
  have hV_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    have hL0 : 0 < (Finset.univ : Region .d2 L).card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
    positivity
  have hmul : nuBad2DC p l q K τ η Φ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      B_bad * vol .d2 R (Finset.univ : Region .d2 L) := by
    rw [nuBad2DC_mul_vol_eq hR hq hp h2l hL K hkq hk0 τ η Φ]
    exact ((Outside.unifSiteLaw .d2 L).mean_le fun a _ => hshift a).trans
      (le_of_eq ((Outside.unifSiteLaw .d2 L).mean_const _))
  exact le_of_mul_le_mul_right hmul hV_pos

lemma nuD2DC_le_of_per_shift {p₁ l₁ q : ℕ} [NeZero p₁] {R B_D : ℝ}
    (hR : 0 < R) (hq : 0 < q) (hp₁ : CellParams L p₁ l₁) (h2l₁ : 2 * l₁ ≤ L) (hL : q ∣ L)
    (W : Window) (Φ : CWave .d2 L)
    (hshift : ∀ a : Sites .d2 L,
      ∑ Q ∈ corners .d2 L q, D_pos_physC p₁ l₁ q W R (translateWaveC a Φ) Q ≤
        B_D * vol .d2 R (Finset.univ : Region .d2 L)) :
    nuD2DC p₁ l₁ q W R Φ ≤ B_D := by
  have hV_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    have hL0 : 0 < (Finset.univ : Region .d2 L).card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
    positivity
  have hmul : nuD2DC p₁ l₁ q W R Φ * vol .d2 R (Finset.univ : Region .d2 L) ≤
      B_D * vol .d2 R (Finset.univ : Region .d2 L) := by
    rw [nuD2DC_mul_vol_eq hR hq hp₁ h2l₁ hL W Φ]
    exact ((Outside.unifSiteLaw .d2 L).mean_le fun a _ => hshift a).trans
      (le_of_eq ((Outside.unifSiteLaw .d2 L).mean_const _))
  exact le_of_mul_le_mul_right hmul hV_pos

/-- Exact occupation of a normalized sector-`h` wave on `Finset.univ` equals `h`. -/
lemma occupation_univ_of_sector {h : ℕ} {ψ : CWave .d2 L}
    (hsec : inSector h ψ) (hunit : nsq ψ = 1) :
    occupation .d2 Finset.univ ψ = (h : ℝ) := by
  unfold occupation
  have h1 : ∑ η : TJConf (Sites .d2 L), ((holes η ∩ Finset.univ).card : ℝ) * ‖ψ η‖ ^ 2 =
      ∑ η : TJConf (Sites .d2 L), (h : ℝ) * ‖ψ η‖ ^ 2 := by
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [Finset.inter_univ]
    by_cases heq : (holes η).card = h
    · rw [heq]
    · rw [hsec η heq, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  rw [h1, ← Finset.mul_sum]
  change (h : ℝ) * nsq ψ = (h : ℝ)
  rw [hunit, mul_one]

/-- Bound `K.origins.card ≤ (64 / w ^ 2) * vol .d2 R univ` from `K.size` (`w * R / 8 ≤ K.k`). -/
lemma cells_origins_card_le_vol {R w : ℝ} (hR : 0 < R) (hw : 0 < w) (K : Cells .d2 L R w) :
    (K.origins.card : ℝ) ≤ (64 / w ^ 2) * vol .d2 R (Finset.univ : Region .d2 L) := by
  have hcard : K.origins.card = (L / K.k) ^ Dim.d2.toNat := by
    unfold Cells.origins
    rw [Finset.card_image_of_injective _ (add_left_injective K.offset), card_corners .d2 K.divides]
  have hL_eq : L = K.k * (L / K.k) := (Nat.mul_div_cancel' K.divides).symm
  have hk_pos : (0 : ℝ) < K.k := Nat.cast_pos.mpr K.pos
  have hdiv : ((L / K.k : ℕ) : ℝ) = (L : ℝ) / (K.k : ℝ) := by
    rw [eq_div_iff hk_pos.ne']
    exact_mod_cast (mul_comm (L / K.k) K.k ▸ hL_eq.symm)
  have hvol : vol .d2 R (Finset.univ : Region .d2 L) = (L : ℝ) ^ 2 / R ^ 2 := by
    unfold vol; rw [Finset.card_univ, card_site]; simp [Dim.toNat]
  rw [hcard, hvol, show Dim.d2.toNat = 2 from rfl, Nat.cast_pow, hdiv, div_pow]
  have hk_ge : w * R / 8 ≤ (K.k : ℝ) := K.size.1
  have hinv : 1 / (K.k : ℝ) ≤ 8 / (w * R) := by
    rw [div_le_div_iff₀ hk_pos (by positivity)]
    linarith
  have hinv_sq : (1 / (K.k : ℝ)) ^ 2 ≤ (8 / (w * R)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hinv 2
  have hL2 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hinv_sq hL2
  have hlhs : (L : ℝ) ^ 2 * (1 / (K.k : ℝ)) ^ 2 = (L : ℝ) ^ 2 / (K.k : ℝ) ^ 2 := by ring
  have hrhs : (L : ℝ) ^ 2 * (8 / (w * R)) ^ 2 = (64 / w ^ 2) * ((L : ℝ) ^ 2 / R ^ 2) := by
    field_simp [hw.ne', hR.ne']; ring
  linarith only [h1, hlhs, hrhs]

/-- Global `nuEmpty2DC` bound from sector hole conservation (`GlueRef2D.global_rawEmptyVolume_le`),
`GlueCov2D.nuEmpty2DC_mul_vol_eq`, and `GlueCov2D.nuBad2DC_mul_vol_eq`. -/
lemma nuEmpty2DC_le_of_sector {R w J b τ η : ℝ} {p l q : ℕ} [NeZero p]
    (hJ : 0 < J) (hRJ : R = polaronR .d2 (4 / J)) (hR : 0 < R) (hw : 1 ≤ w)
    (_hb : 0 < b) (_hb8 : b < 1 / 8) (hη : 0 < η)
    (hq : 0 < q) (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    {Φ : CWave .d2 L} (hunit : nsq Φ = 1)
    (hsec : inSector ⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ Φ)
    (hη_small : 128 * η / rhoStarConst .d2 ≤ 2 * b)
    (hbad_small : nuBad2DC p l q K τ η Φ / rhoStarConst .d2 ≤ 2 * b)
    (hV_big : 1 / (rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L)) ≤ 4 * b) :
    nuEmpty2DC p l q K τ η Φ ≤ 16 * b := by
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hρ_pos : 0 < rhoStarConst .d2 := Sec1.rhoStarConst_pos .d2
  have hV_pos : 0 < vol .d2 R (Finset.univ : Region .d2 L) := by
    unfold vol
    have hL0 : 0 < (Finset.univ : Region .d2 L).card := Finset.card_pos.mpr ⟨0, Finset.mem_univ _⟩
    positivity
  let V := vol .d2 R (Finset.univ : Region .d2 L)
  -- Express `cutoff .d2 J (8 * b) * torusSites .d2 L = (1 - 8 * b) * rhoStarConst .d2 * V`
  have hcut_eq : cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ) =
      (1 - 8 * b) * rhoStarConst .d2 * V := by
    have hvol_pow : J ^ densExp .d2 = (R ^ 2)⁻¹ := by
      have h1 := WeakExchange.length_vol .d2 hJ
      rw [← hRJ] at h1
      have hd : (Dim.d2.toReal : ℝ) = 2 := by norm_num [Dim.toReal]
      rw [hd, Real.rpow_neg hR.le, Real.rpow_two] at h1
      exact h1.symm
    have hV_eq : V = (torusSites .d2 L : ℝ) / R ^ 2 := by
      unfold V vol torusSites; rw [Finset.card_univ, card_site]; rfl
    unfold cutoff
    have hde : Dim.d2.toReal / (Dim.d2.toReal + 2) = densExp .d2 := rfl
    rw [hde, hvol_pow, hV_eq]
    ring
  have hh_lb : (1 - 8 * b) * rhoStarConst .d2 * V - 1 ≤
      (⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ : ℝ) := by
    rw [← hcut_eq]
    linarith [Nat.lt_floor_add_one (cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ))]
  -- Per-shift `global_rawEmptyVolume_le` averaged over `P, ω`
  have hper_a : ∀ a : Sites .d2 L,
      rhoStarConst .d2 * partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (translateWaveC a Φ) ω) Finset.univ) ≤
      8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ) +
      partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (translateWaveC a Φ) ω) Finset.univ) := by
    intro a
    let ψ := translateWaveC a Φ
    let φ_C := ψ
    have hψ_unit : nsq ψ = 1 := (nsq_translateWaveC a Φ).trans hunit
    have hψ_sec : inSector ⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ ψ :=
      sector_translateWaveC a hsec
    have hψ_occ : occupation .d2 Finset.univ ψ =
        (⌊cutoff .d2 J (8 * b) * (torusSites .d2 L : ℝ)⌋₊ : ℝ) :=
      occupation_univ_of_sector hψ_sec hψ_unit
    -- Pointwise inequality via `global_rawEmptyVolume_le` (note `untruncEmptyVolume = rawEmptyVolume` and `untruncBadCharge = rawBadCharge`)
    have hpt : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
        rhoStarConst .d2 * Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ ≤
        rhoStarConst .d2 * V - (partRawPair P φ_C ω).localTrace Finset.univ +
          2 * η * (K.origins.card : ℝ) +
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ := fun P ω => by
      have h := global_rawEmptyVolume_le hR hw0 (by positivity : 0 ≤ 2 * η) K
        (partRawPair P φ_C ω) (partNoReadRegion τ P Finset.univ ω) (Finset.subset_univ _)
      exact h
    -- Integrability of LHS and RHS terms
    have hi_emp : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          (rhoStarConst .d2 * Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
      refine (integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω *
          Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P φ_C ω) Finset.univ)
        fun Ω₀ => integrable_part_weighted_bounded P φ_C
          (measurable_part_badCharge_and_empty K η P Ω₀ Finset.univ φ_C).2.2.1
          (M := (K.origins.card : ℝ) * V) fun ω => by
          classical
          rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
            split_ifs
            · unfold vol; positivity
            · exact le_rfl)]
          unfold Outside.untruncEmptyVolume
          have hle : ∑ z ∈ K.inside (Finset.univ : Region .d2 L),
              (if Outside.untruncEmpty R (2 * η) Ω₀ (partRawPair P φ_C ω) (K.large z)
               then vol .d2 R (K.box z) else 0) ≤ ∑ _z ∈ K.origins, V := by
            refine (Finset.sum_le_sum fun z _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => hV_pos.le)
            split_ifs
            · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_univ _)))
                (by positivity)
            · exact hV_pos.le
          simpa [Finset.sum_const, nsmul_eq_mul] using hle).const_mul _ |>.congr
        (Filter.Eventually.of_forall fun ω => by ring)
    have hi_const : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          (rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ)))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P =>
      (integral_partSpinLabelWeight P φ_C).1.mul_const _
    have hi_tr : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Finset.univ)
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
      refine integrable_part_weighted_bounded P φ_C
        (by
          unfold Pair.localTrace
          exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ =>
            Complex.measurable_re.comp (by
              simpa [partRawPair_Γ] using measurable_partRawDensityMatrix P φ_C (x, i) (x, i)))
        (M := (torusSites .d2 L : ℝ)) fun ω => ?_
      rw [abs_of_nonneg (Pair.localTrace_nonneg _ _)]
      simpa [Finset.card_univ, card_site, torusSites] using localTrace_le_card_2d (partRawPair P φ_C ω) Finset.univ
    have hi_bad : ∀ P : PartDraw .d2 L p l,
        Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
            (partRawPair P φ_C ω) Finset.univ)
          (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
      refine integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω *
          Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ_C ω) Finset.univ) fun Ω₀ => ?_
      refine integrable_part_weighted_bounded P φ_C
        (measurable_part_badCharge_and_empty K η P Ω₀ Finset.univ φ_C).1
        (M := (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ))) fun ω => ?_
      classical
      rw [abs_of_nonneg (Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
        · exact le_rfl)]
      unfold Outside.untruncBadCharge
      have hle : ∑ z ∈ K.inside (Finset.univ : Region .d2 L),
          (if Outside.untruncBad R (2 * η) Ω₀ (partRawPair P φ_C ω) (K.large z)
           then 1 + (partRawPair P φ_C ω).localTrace (K.large z) else 0) ≤
          ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) := by
        refine (Finset.sum_le_sum fun z _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        split_ifs
        · have h1 := localTrace_le_card_2d (partRawPair P φ_C ω) (K.large z)
          have h2 : (K.large z).card ≤ torusSites .d2 L := by
            simpa [Finset.card_univ, card_site, torusSites] using Finset.card_le_card (Finset.subset_univ (K.large z))
          linarith [h1.trans (Nat.cast_le.mpr h2)]
        · positivity
      have hconst : ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) =
          (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      linarith only [hle, hconst]
    have hm := partSingleMean2D_mono ψ
      (fun P ω => rhoStarConst .d2 * Outside.untruncEmptyVolume K (2 * η)
        (partNoReadRegion τ P Finset.univ ω) (partRawPair P φ_C ω) Finset.univ)
      (fun P ω => (rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ) -
        (partRawPair P φ_C ω).localTrace Finset.univ) +
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P φ_C ω) Finset.univ)
      hi_emp
      (fun P => (((hi_const P).sub (hi_tr P)).add (hi_bad P)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring))
      (fun P ω => by linarith only [hpt P ω])
    have hconst_m : partSingleMean2DC p l ψ (fun _ _ => rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ)) =
        rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ) :=
      partSingleMean2D_const hψ_unit (rhoStarConst .d2 * V + 2 * η * (K.origins.card : ℝ))
    rw [partSingleMean2D_scale ψ (rhoStarConst .d2),
        partSingleMean2D_add ψ _ _
          (fun P => ((hi_const P).sub (hi_tr P)).congr
            (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.sub_apply]; ring))
          hi_bad,
        partSingleMean2D_sub ψ _ _ hi_const hi_tr,
        hconst_m,
        partSingleMean2D_rawPair_localTrace Finset.univ ψ,
        hψ_occ] at hm
    linarith only [hm, hh_lb]
  -- Average over `a : Sites .d2 L` via `nuEmpty2DC_mul_vol_eq` and `nuBad2DC_mul_vol_eq`
  have havg := (Outside.unifSiteLaw .d2 L).mean_le fun a _ => hper_a a
  have hmean_lhs : (Outside.unifSiteLaw .d2 L).mean (fun a =>
      rhoStarConst .d2 * partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (translateWaveC a Φ) ω) Finset.univ)) =
      rhoStarConst .d2 * (nuEmpty2DC p l q K τ η Φ * V) := by
    rw [Law.mean_scale, nuEmpty2DC_mul_vol_eq hR hq hp h2l hL K hkq hk0 τ η Φ]
  have hmean_rhs : (Outside.unifSiteLaw .d2 L).mean (fun a =>
      8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ) +
      partSingleMean2DC p l (translateWaveC a Φ) (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (partRawPair P (translateWaveC a Φ) ω) Finset.univ)) =
      8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ) +
      nuBad2DC p l q K τ η Φ * V := by
    unfold Law.mean
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [(Outside.unifSiteLaw .d2 L).total, one_mul]
    change (8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ)) +
        (Outside.unifSiteLaw .d2 L).mean _ =
      (8 * b * rhoStarConst .d2 * V + 1 + 2 * η * (K.origins.card : ℝ)) +
        nuBad2DC p l q K τ η Φ * vol .d2 R (Finset.univ : Region .d2 L)
    rw [← nuBad2DC_mul_vol_eq hR hq hp h2l hL K hkq hk0 τ η Φ]
  rw [hmean_lhs, hmean_rhs] at havg
  have hcard_V : (K.origins.card : ℝ) ≤ 64 * V := by
    have h1 := cells_origins_card_le_vol hR hw0 K
    have hw2 : 1 ≤ w ^ 2 := by nlinarith
    have h64 : 64 / w ^ 2 ≤ 64 := div_le_self (by norm_num) hw2
    exact h1.trans (mul_le_mul_of_nonneg_right h64 hV_pos.le)
  have hη_term : 2 * η * (K.origins.card : ℝ) ≤ 2 * b * (rhoStarConst .d2 * V) := by
    have h1 : 2 * η * (K.origins.card : ℝ) ≤ 128 * η * V := by
      have := mul_le_mul_of_nonneg_left hcard_V (by positivity : 0 ≤ 2 * η)
      linarith
    have h2 : 128 * η ≤ 2 * b * rhoStarConst .d2 := (div_le_iff₀ hρ_pos).mp hη_small
    have h3 := mul_le_mul_of_nonneg_right h2 hV_pos.le
    linarith
  have hbad_term : nuBad2DC p l q K τ η Φ * V ≤ 2 * b * (rhoStarConst .d2 * V) := by
    have h1 : nuBad2DC p l q K τ η Φ ≤ 2 * b * rhoStarConst .d2 := (div_le_iff₀ hρ_pos).mp hbad_small
    have h2 := mul_le_mul_of_nonneg_right h1 hV_pos.le
    linarith
  have hone_term : (1 : ℝ) ≤ 4 * b * (rhoStarConst .d2 * V) := by
    have h1 := (div_le_iff₀ (mul_pos hρ_pos hV_pos)).mp hV_big
    linarith
  have htot : nuEmpty2DC p l q K τ η Φ * (rhoStarConst .d2 * V) ≤
      (16 * b) * (rhoStarConst .d2 * V) := by
    linarith only [havg, hη_term, hbad_term, hone_term]
  exact le_of_mul_le_mul_right htot (mul_pos hρ_pos hV_pos)

end GlobalNuBounds

/-! ### Part 4: Exact collar-boundary `Z = nonVoidZone` vs `Finset.univ` agreement on `QO` -/

section BoundaryZoneAgreement

variable {L : ℕ} [NeZero L]

private lemma torusMaxDist_large_le {R w : ℝ} (_hR : 0 < R) (_hw : 0 < w)
    (K : Cells .d2 L R w) {z x : Sites .d2 L} (hx : x ∈ K.large z) :
    (torusMaxDist x z : ℝ) ≤ 21 * w * R := by
  classical
  have hx' := (Finset.mem_filter.mp hx).2
  have h1 : ∀ j : Fin 2, (((min (x j - z j).val (L - (x j - z j).val)) : ℕ) : ℝ) ≤ 21 * w * R := by
    intro j
    obtain ⟨m, hm_eq, hlo, hhi⟩ := hx' j
    have hkk : (K.k : ℝ) ≤ w * R / 4 := K.size.2
    have hk1 : (1 : ℝ) ≤ K.k := Nat.one_le_cast.mpr K.pos
    have hm_abs : (|m| : ℝ) ≤ 21 * w * R := by
      rw [abs_le]
      constructor <;> linarith
    have htd : min (x j - z j).val (L - (x j - z j).val) ≤ m.natAbs := by
      have hdiff : x j - z j = (m : ZMod L) := hm_eq.symm
      rcases Int.natAbs_eq m with hpos_m | hneg_m
      · have hcast : x j - z j = ((m.natAbs : ℕ) : ZMod L) := by
          rw [hdiff, ← Int.cast_natCast, ← hpos_m]
        calc min (x j - z j).val (L - (x j - z j).val)
            ≤ (x j - z j).val := Nat.min_le_left _ _
          _ = ((m.natAbs : ℕ) : ZMod L).val := by rw [hcast]
          _ = m.natAbs % L := ZMod.val_natCast L m.natAbs
          _ ≤ m.natAbs := Nat.mod_le _ _
      · by_cases h0 : x j - z j = 0
        · simp [h0]
        · have hneg_val : L - (x j - z j).val = (z j - x j).val := by
            have h1 : (-(x j - z j)).val = L - (x j - z j).val := by
              rw [ZMod.neg_val, ite_eq_right h0]
            have h2 : -(x j - z j) = z j - x j := by ring
            rw [← h2, h1]
          have hcast : z j - x j = ((m.natAbs : ℕ) : ZMod L) := by
            have hneg : -(x j - z j) = z j - x j := by ring
            rw [← hneg, hdiff, ← Int.cast_neg, ← Int.cast_natCast]
            congr 1; omega
          calc min (x j - z j).val (L - (x j - z j).val)
              ≤ L - (x j - z j).val := Nat.min_le_right _ _
            _ = (z j - x j).val := hneg_val
            _ = ((m.natAbs : ℕ) : ZMod L).val := by rw [hcast]
            _ = m.natAbs % L := ZMod.val_natCast L m.natAbs
            _ ≤ m.natAbs := Nat.mod_le _ _
    have hm_nat : (m.natAbs : ℝ) ≤ 21 * w * R := by
      have habs : ((m.natAbs : ℕ) : ℝ) = (|m| : ℝ) := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith only [habs, hm_abs]
    exact (Nat.cast_le.mpr htd).trans hm_nat
  have hsup : torusMaxDist x z = Finset.univ.sup (fun j : Fin 2 =>
      min (x j - z j).val (L - (x j - z j).val)) := rfl
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Fin 2 => min (x j - z j).val (L - (x j - z j).val))
  rw [hsup, hj]
  exact h1 j

private lemma mem_enlarged_of_mem_cube_dist_lt {q : ℕ} (hq : 0 < q) (hL : q ∣ L) (hqL : q ≤ L)
    {c z x : Sites .d2 L} (hc : c ∈ corners .d2 L q) (hz : z ∈ cube q c)
    (hdist : torusMaxDist x z ≤ q) :
    x ∈ enlarged .d2 L q c := by
  have hcoord : ∀ j : Fin 2, ∃ u : ℤ, |u| ≤ (q : ℤ) ∧ x j = z j + (u : ZMod L) := by
    intro j
    have htd : min (x j - z j).val (L - (x j - z j).val) ≤ q :=
      (Finset.le_sup (f := fun i => min (x i - z i).val (L - (x i - z i).val)) (Finset.mem_univ j)).trans hdist
    by_cases hle : (x j - z j).val ≤ L - (x j - z j).val
    · have hv : (x j - z j).val ≤ q := by omega
      refine ⟨((x j - z j).val : ℤ), by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv, ?_⟩
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    · have h0 : x j - z j ≠ 0 := by
        intro h; rw [h, ZMod.val_zero] at hle; omega
      have hneg_val : L - (x j - z j).val = (z j - x j).val := by
        have h1 : (-(x j - z j)).val = L - (x j - z j).val := by
          rw [ZMod.neg_val, ite_eq_right h0]
        have h2 : -(x j - z j) = z j - x j := by ring
        rw [← h2, h1]
      have hv : (z j - x j).val ≤ q := by omega
      refine ⟨-((z j - x j).val : ℤ), by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hv, ?_⟩
      simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; ring
  choose u hu hxu using hcoord
  exact Outside.mem_enlarged_of_offset hc hq hL hqL hz u hu (funext hxu)

/-- For any surface cube `Q ∈ QO = surfaceCubes .d2 q O_r`, any small cell `z ∈ K.inside (enlarged Q)`,
and any site `x ∈ K.large z`, the `[J] §8.1` partition cell `partCell P (partCellOf P x)` lies
entirely inside `Outside.nonVoidZone .d2 L q u`. -/
lemma partCell_subset_nonVoidZone_of_mem_large_QO {q M r p l : ℕ} [NeZero p]
    (D : Grid .d2 L q) {R w J b : ℝ} (K : Cells .d2 L R w)
    (hp : CellParams L p l) (h2l : 2 * l ≤ q)
    (hR : 0 < R) (hw : 0 < w) (h1000 : 1000 * w * R ≤ (q : ℝ))
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites .d2 L → Kind} {g : CWave .d2 L} (hg : D.complexAllowed J b M u g)
    {Q : Sites .d2 L} (hQ : Q ∈ surfaceCubes .d2 q (Absorb.outerRegion .d2 L q u r))
    {z : Sites .d2 L} (hz : z ∈ K.inside (enlarged .d2 L q Q))
    {x : Sites .d2 L} (hx : x ∈ K.large z)
    (P : PartDraw .d2 L p l) :
    partCell P (partCellOf P x) ⊆ Outside.nonVoidZone .d2 L q u := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  -- 1. `z ∈ K.box z ⊆ enlarged Q`, so `∃ c₁ ∈ corners, torusMaxDist c₁ Q ≤ q ∧ z ∈ cube q c₁`
  have hz_box : z ∈ K.box z := by
    simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and, sub_self,
      ZMod.val_zero]
    intro _; exact K.pos
  have hz_enl : z ∈ enlarged .d2 L q Q := (Finset.mem_filter.mp hz).2 hz_box
  rcases Finset.mem_biUnion.mp hz_enl with ⟨c₁, hc₁_f, hz_c₁⟩
  obtain ⟨hc₁_cor, hc₁_d⟩ := Finset.mem_filter.mp hc₁_f
  -- 2. `torusMaxDist x z ≤ 21 * w * R ≤ q`, so `x ∈ enlarged c₁`
  have hxz : torusMaxDist x z ≤ q := by
    have h1 := torusMaxDist_large_le hR hw K hx
    have h2 : (torusMaxDist x z : ℝ) ≤ (q : ℝ) := h1.trans (by linarith)
    exact_mod_cast h2
  have hx_enl : x ∈ enlarged .d2 L q c₁ :=
    mem_enlarged_of_mem_cube_dist_lt D.positive D.divides hqL hc₁_cor hz_c₁ hxz
  -- 3. Hence `∃ c₂ ∈ corners, torusMaxDist c₂ c₁ ≤ q ∧ x ∈ cube q c₂`, so `c₂ = siteCorner q x`
  rcases Finset.mem_biUnion.mp hx_enl with ⟨c₂, hc₂_f, hx_c₂⟩
  obtain ⟨hc₂_cor, hc₂_d⟩ := Finset.mem_filter.mp hc₂_f
  -- 4. `torusMaxDist c₂ Q ≤ 2 * q`, so `c₂ ∈ neighborhood .d2 q 2 Q`, hence `u c₂ = .full ≠ .void`
  have hc₂_Q : torusMaxDist c₂ Q ≤ 2 * q := by
    have htri := Whitney.torusMaxDist_triangle c₂ c₁ Q
    omega
  have hQ_cor : Q ∈ corners .d2 L q := (Finset.mem_filter.mp hQ).1
  have hc₂_nb : c₂ ∈ neighborhood .d2 q 2 Q := by
    rw [Absorb.mem_neighborhood_iff D.positive D.divides hQ_cor hc₂_cor]
    exact hc₂_Q
  have hQ_B : Q ∈ Absorb.collarBoundary .d2 q (Absorb.outerRegion .d2 L q u r) :=
    Absorb.surfaceCubes_subset_collarBoundary _ hQ
  have hfull : u c₂ = Kind.full := Absorb.ZCase.full_near_collarBoundary D hr hrM hg hQ_B hc₂_nb
  have hc₂_nv : c₂ ∈ Outside.nonVoidCubes .d2 L q u :=
    Finset.mem_filter.mpr ⟨hc₂_cor, by rw [hfull]; decide⟩
  -- 5. By `partCell_subset_enlarged_of_mem_cube`, `partCell P (partCellOf P x) ⊆ enlarged c₂ ⊆ nonVoidZone`
  intro y hy
  exact Finset.mem_biUnion.mpr ⟨c₂, hc₂_nv,
    partCell_subset_enlarged_of_mem_cube hp D.positive D.divides h2l hqL P hc₂_cor hx_c₂ hy⟩

/-- Agreement of `vEmptyNoRead2DC` between `Z = nonVoidZone .d2 L q u` and `Finset.univ` on `QO`. -/
lemma vEmptyNoRead2DC_eq_univ_on_QO {q M r p l : ℕ} [NeZero p]
    (D : Grid .d2 L q) {R w J b τ η : ℝ} (K : Cells .d2 L R w)
    (hp : CellParams L p l) (h2l : 2 * l ≤ q)
    (hR : 0 < R) (hw : 0 < w) (h1000 : 1000 * w * R ≤ (q : ℝ))
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites .d2 L → Kind} {g : CWave .d2 L} (hg : D.complexAllowed J b M u g)
    {Q : Sites .d2 L} (hQ : Q ∈ surfaceCubes .d2 q (Absorb.outerRegion .d2 L q u r)) :
    vEmptyNoRead2DC p l q K τ η (Outside.nonVoidZone .d2 L q u) g Q =
      vEmptyNoRead2DC p l q K τ η Finset.univ g Q := by
  have h2lL : 2 * l ≤ L := h2l.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
  unfold vEmptyNoRead2DC partSingleMean2DC Law.mean
  refine Finset.sum_congr rfl fun P _ => congrArg _ <|
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => congrArg _ ?_)
  unfold Outside.untruncEmptyVolume
  refine Finset.sum_congr rfl fun z hz => ?_
  have hiff : Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
        (partRawPair P g ω) (K.large z) ↔
      Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P g ω) (K.large z) := by
    have hinter : K.large z ∩ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω =
        K.large z ∩ partNoReadRegion τ P Finset.univ ω := by
      ext x
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hx, h⟩
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact ⟨hx, (mem_partNoReadRegion_iff hp h2lL).mpr ⟨Finset.subset_univ _, h1.2⟩⟩
      · rintro ⟨hx, h⟩
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact ⟨hx, (mem_partNoReadRegion_iff hp h2lL).mpr
          ⟨partCell_subset_nonVoidZone_of_mem_large_QO D K hp h2l hR hw h1000 hr hrM hg hQ hz hx P,
           h1.2⟩⟩
    unfold Outside.untruncEmpty
    rw [hinter]
  by_cases h : Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
      (partRawPair P g ω) (K.large z)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Agreement of `betaNoRead2DC` between `Z = nonVoidZone .d2 L q u` and `Finset.univ` on `QO`. -/
lemma betaNoRead2DC_eq_univ_on_QO {q M r p l : ℕ} [NeZero p]
    (D : Grid .d2 L q) {R w J b τ η : ℝ} (K : Cells .d2 L R w)
    (hp : CellParams L p l) (h2l : 2 * l ≤ q)
    (hR : 0 < R) (hw : 0 < w) (h1000 : 1000 * w * R ≤ (q : ℝ))
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites .d2 L → Kind} {g : CWave .d2 L} (hg : D.complexAllowed J b M u g)
    {Q : Sites .d2 L} (hQ : Q ∈ surfaceCubes .d2 q (Absorb.outerRegion .d2 L q u r)) :
    betaNoRead2DC p l q K τ η (Outside.nonVoidZone .d2 L q u) g Q =
      betaNoRead2DC p l q K τ η Finset.univ g Q := by
  have h2lL : 2 * l ≤ L := h2l.trans (Nat.le_of_dvd (NeZero.pos L) D.divides)
  unfold betaNoRead2DC partSingleMean2DC Law.mean
  refine Finset.sum_congr rfl fun P _ => congrArg _ <|
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω => congrArg _ ?_)
  unfold Outside.untruncBadCharge
  refine Finset.sum_congr rfl fun z hz => ?_
  have hiff : Outside.untruncBad R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
        (partRawPair P g ω) (K.large z) ↔
      Outside.untruncBad R (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P g ω) (K.large z) := by
    have hmem_iff : ∀ x ∈ K.large z,
        x ∈ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω ↔
          x ∈ partNoReadRegion τ P Finset.univ ω := fun x hx => by
      constructor
      · intro h
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact (mem_partNoReadRegion_iff hp h2lL).mpr ⟨Finset.subset_univ _, h1.2⟩
      · intro h
        have h1 := (mem_partNoReadRegion_iff hp h2lL).mp h
        exact (mem_partNoReadRegion_iff hp h2lL).mpr
          ⟨partCell_subset_nonVoidZone_of_mem_large_QO D K hp h2l hR hw h1000 hr hrM hg hQ hz hx P,
           h1.2⟩
    have hinter : K.large z ∩ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω =
        K.large z ∩ partNoReadRegion τ P Finset.univ ω := by
      ext x; simp only [Finset.mem_inter]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hmem_iff x hx).mp h⟩, fun ⟨hx, h⟩ => ⟨hx, (hmem_iff x hx).mpr h⟩⟩
    have hsdiff : K.large z \ partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω =
        K.large z \ partNoReadRegion τ P Finset.univ ω := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, mt (hmem_iff x hx).mpr h⟩, fun ⟨hx, h⟩ => ⟨hx, mt (hmem_iff x hx).mp h⟩⟩
    unfold Outside.untruncBad Outside.untruncFull Outside.untruncEmpty
    rw [hsdiff, hinter]
  by_cases h : Outside.untruncBad R (2 * η) (partNoReadRegion τ P (Outside.nonVoidZone .d2 L q u) ω)
      (partRawPair P g ω) (K.large z)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

end BoundaryZoneAgreement

lemma cellSides_rpow_eventually {c₀ w : ℝ} (hc₀ : 0 < c₀) (hw0 : 0 < w) :
    ∀ᶠ R : ℝ in atTop,
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (smallCellSide2D R : ℝ) ∧
      (smallCellSide2D R : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) ∧
      R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) ∧
      (largeCellSide2D R c₀ w : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := by
  let R_big := max (max (40 ^ 4 : ℝ) ((w / c₀ + 2) ^ 5)) ((c₀ / w + 1) ^ 10)
  filter_upwards [eventually_ge_atTop R_big] with R hR
  have hR40 : (40 : ℝ) ^ 4 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR16 : 16 ≤ R := by norm_num at hR40 ⊢; linarith
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith only [hR16]
  have hl_lo : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (smallCellSide2D R : ℝ) := by
    have hpow : R ^ ((9 : ℝ) / 20) ≤ (smallCellSide2D R : ℝ) := by
      unfold smallCellSide2D Exterior.side
      have hrt : Exterior.root R ^ 9 = R ^ ((9 : ℝ) / 20) := by
        unfold Exterior.root
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1; norm_num
      rw [← hrt]
      exact Nat.le_ceil _
    exact (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)).trans hpow
  have hl_hi : (smallCellSide2D R : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := by
    have hrt1 : 1 ≤ Exterior.root R := by
      unfold Exterior.root; exact Real.one_le_rpow hR1 (by norm_num)
    have hcb := Exterior.ceil_bounds hrt1 9
    have h2 : (smallCellSide2D R : ℝ) ≤ 2 * R ^ ((9 : ℝ) / 20) := by
      unfold smallCellSide2D Exterior.side
      have hrt : Exterior.root R ^ 9 = R ^ ((9 : ℝ) / 20) := by
        unfold Exterior.root
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1; norm_num
      rw [← hrt]; exact hcb.2
    have h2_le : (2 : ℝ) ≤ R ^ ((9 : ℝ) / 20) := by
      have hpow : (2 : ℝ) ^ 20 ≤ R ^ 9 := by
        have h16 : (16 : ℝ) ^ 9 ≤ R ^ 9 := pow_le_pow_left₀ (by norm_num) hR16 9
        norm_num at h16 ⊢; linarith
      have h20 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
          show ((20 : ℕ) : ℝ) * (1 / 20) = 1 by norm_num, Real.rpow_one,
          show ((9 : ℕ) : ℝ) * (1 / 20) = 9 / 20 by norm_num] at h20
      exact h20
    have hmul : 2 * R ^ ((9 : ℝ) / 20) ≤ R ^ ((9 : ℝ) / 20) * R ^ ((9 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right h2_le (by positivity)
    rw [← Real.rpow_add hR0] at hmul
    exact h2.trans (hmul.trans (by
      have : (9 : ℝ) / 20 + 9 / 20 = 1 - 1 / 10 := by norm_num
      rw [this]))
  have hsqrt_pos : 0 < Real.sqrt (w * R / c₀) := Real.sqrt_pos.mpr (by positivity)
  have hlo_sq : (R ^ ((1 : ℝ) / 3 + 1 / 10)) ^ 2 ≤ w * R / c₀ := by
    have h1 : (R ^ ((1 : ℝ) / 3 + 1 / 10)) ^ 2 = R ^ ((13 : ℝ) / 15) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; norm_num
    rw [h1]
    have h2 : c₀ / w ≤ R ^ ((2 : ℝ) / 15) := by
      have hb1 : (c₀ / w + 1) ^ 10 ≤ R := (le_max_right _ _).trans hR
      have hb2 : (c₀ / w + 1) ≤ R ^ ((1 : ℝ) / 10) := by
        have := Real.rpow_le_rpow (by positivity) hb1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at this
        exact this
      have hb3 : R ^ ((1 : ℝ) / 10) ≤ R ^ ((2 : ℝ) / 15) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hR0.le ((13 : ℝ) / 15))
    rw [← Real.rpow_add hR0, show (2 : ℝ) / 15 + 13 / 15 = 1 by norm_num, Real.rpow_one] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ w / c₀ by positivity)
    have hlhs : w / c₀ * (c₀ / w * R ^ ((13 : ℝ) / 15)) = R ^ ((13 : ℝ) / 15) := by
      field_simp [hw0.ne', hc₀.ne']
    have hrhs : w / c₀ * R = w * R / c₀ := by ring
    linarith
  have hl1_lo : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ (largeCellSide2D R c₀ w : ℝ) := by
    unfold largeCellSide2D
    have hs : R ^ ((1 : ℝ) / 3 + 1 / 10) ≤ Real.sqrt (w * R / c₀) :=
      Real.le_sqrt_of_sq_le hlo_sq
    have hc : Real.sqrt (w * R / c₀) ≤ (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hl1_hi : (largeCellSide2D R c₀ w : ℝ) ≤ R ^ ((1 : ℝ) - 1 / 10) := by
    unfold largeCellSide2D
    push_cast
    have hc : (⌈Real.sqrt (w * R / c₀)⌉₊ : ℝ) ≤ Real.sqrt (w * R / c₀) + 1 :=
      (Nat.ceil_lt_add_one hsqrt_pos.le).le
    have h1 : (w / c₀ + 2) ^ 5 ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
    have h2 : w / c₀ + 2 ≤ R ^ ((1 : ℝ) / 5) := by
      have := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at this
      exact this
    have h3 : Real.sqrt (w * R / c₀) ≤ R ^ ((3 : ℝ) / 5) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq3 : (R ^ ((3 : ℝ) / 5)) ^ 2 = R ^ ((6 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]; congr 1; norm_num
      rw [hsq3]
      have hmul := mul_le_mul_of_nonneg_right (show w / c₀ ≤ R ^ ((1 : ℝ) / 5) by linarith) hR0.le
      have hprod : R ^ ((1 : ℝ) / 5) * R = R ^ ((6 : ℝ) / 5) := by
        calc R ^ ((1 : ℝ) / 5) * R = R ^ ((1 : ℝ) / 5) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = R ^ ((6 : ℝ) / 5) := by rw [← Real.rpow_add hR0]; congr 1; norm_num
      linarith [hmul, hprod, show w * R / c₀ = w / c₀ * R by ring]
    have h4 : 20 * (Real.sqrt (w * R / c₀) + 1) ≤ 40 * R ^ ((3 : ℝ) / 5) := by
      have h1r : (1 : ℝ) ≤ R ^ ((3 : ℝ) / 5) := Real.one_le_rpow hR1 (by norm_num)
      linarith
    have h5 : (40 : ℝ) ≤ R ^ ((3 : ℝ) / 10) := by
      have h40_10 : (40 : ℝ) ^ 10 ≤ R ^ 3 := by
        have hpow : ((40 : ℝ) ^ 4) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR40 3
        have h12 : (40 : ℝ) ^ 10 ≤ ((40 : ℝ) ^ 4) ^ 3 := by norm_num
        linarith
      have h10 := Real.rpow_le_rpow (by positivity) h40_10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul hR0.le,
          show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one,
          show ((3 : ℕ) : ℝ) * (1 / 10) = 3 / 10 by norm_num] at h10
      exact h10
    have h6 : 40 * R ^ ((3 : ℝ) / 5) ≤ R ^ ((9 : ℝ) / 10) := by
      calc 40 * R ^ ((3 : ℝ) / 5) ≤ R ^ ((3 : ℝ) / 10) * R ^ ((3 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = R ^ ((9 : ℝ) / 10) := by rw [← Real.rpow_add hR0]; congr 1; norm_num
    have h910 : (9 : ℝ) / 10 = 1 - 1 / 10 := by norm_num
    rw [← h910]
    linarith
  exact ⟨hl_lo, hl_hi, hl1_lo, hl1_hi⟩




end SquareTJ.PlanarZ
