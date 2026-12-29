-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Reference estimates for scalar complex states, adapted from SquareTJ.GlueHelpers2D.
module

public import FixedU.PlanarShift
public import FixedU.PlanarFinite
public import WeakExchange.AbsorbBudget
public import WeakExchange.ManyCollar
public import WeakExchange.PressureLimit
public import WeakExchange.CellSurface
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

section GlobalIdentities
variable {L : ℕ} [NeZero L]
lemma card_corners_mul_s1_sq {R : ℝ} (hR : 0 < R) {q : ℕ} (hq : 0 < q) (hL : q ∣ L) :
    ((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2 = vol .d2 R (Finset.univ : Region .d2 L) := by
  have hcov : (corners .d2 L q).biUnion (cube q) = Finset.univ := Absorb.biUnion_corners_cube hq
  have hdisj : ((corners .d2 L q) : Set (Sites .d2 L)).PairwiseDisjoint (cube q) := by
    intro a ha b hb hne
    change Disjoint (cube q a) (cube q b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have h1 := Whitney.eq_cornerOf_of_mem_cube hL ha hxa
    have h2 := Whitney.eq_cornerOf_of_mem_cube hL hb hxb
    exact hne (h1.trans h2.symm)
  have hcard_cube : ∀ a ∈ corners .d2 L q, (cube q a).card = q ^ 2 := fun a _ =>
    cube_card q (Nat.le_of_dvd (NeZero.pos L) hL) a
  have htot : (corners .d2 L q).card * q ^ 2 = (Finset.univ : Region .d2 L).card := by
    rw [← hcov, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl hcard_cube, Finset.sum_const, smul_eq_mul]
  change ((corners .d2 L q).card : ℝ) * ((q : ℝ) / R) ^ 2 =
    ((Finset.univ : Region .d2 L).card : ℝ) / R ^ 2
  rw [← htot]
  push_cast
  field_simp [hR.ne']

lemma localTrace_le_card_2d (p : Pair .d2 L) (B : Region .d2 L) :
    p.localTrace B ≤ (B.card : ℝ) := by
  unfold Pair.localTrace
  calc ∑ x ∈ B, ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re
      ≤ ∑ x ∈ B, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        have hle : ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re ≤
            ∑ i : Fin 2, (spinProjection p.Ω p.χ (x, i) (x, i)).re :=
          Finset.sum_le_sum fun i _ => by
            have h := (Complex.nonneg_iff.mp (p.cap.diag_nonneg (i := (x, i)))).1
            simp only [Matrix.sub_apply, Complex.sub_re] at h
            change 0 ≤ (spinProjection p.Ω p.χ (x, i) (x, i)).re - (p.Γ (x, i) (x, i)).re at h
            linarith
        refine hle.trans ?_
        simp only [spinProjection, Matrix.of_apply, rankOneProj]
        split_ifs
        · have hu := p.unit x
          have hre : ∀ i : Fin 2, (p.χ x i * star (p.χ x i)).re = ‖p.χ x i‖ ^ 2 := fun i => by
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          simp_rw [hre]; exact hu.le
        · simp
    _ = (B.card : ℝ) := by simp


end GlobalIdentities
/-! ### Part 1: Global `u = .unread` (`Z = Finset.univ`) trace-loss, Step 1 exchange, and kinetic bound -/

section GlobalUnreadHelpers

variable {L : ℕ} [NeZero L]

lemma nonVoidZone_unread {q : ℕ} (hq : 0 < q) :
    Outside.nonVoidZone .d2 L q (fun _ => Kind.unread) = Finset.univ := by
  ext x
  simp only [Outside.nonVoidZone, Outside.nonVoidCubes, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, iff_true]
  refine ⟨Outside.siteCorner q x, ⟨Outside.siteCorner_mem_corners hq x, by decide⟩, ?_⟩
  exact Outside.cube_subset_enlarged (Outside.siteCorner_mem_corners hq x)
    (Outside.mem_cube_siteCorner hq x)

lemma allowed_unread {q M : ℕ} (D : Grid .d2 L q) (J b : ℝ) (f : CWave .d2 L) :
    D.complexAllowed J b M (fun _ => Kind.unread) f := by
  refine ⟨fun _ _ _ _ => trivial, fun _ _ h => (h (Or.inr rfl)).elim⟩

lemma weightedKinetic_const_one (R : ℝ) (f : CWave .d2 L) :
    Absorb.ZCase.weightedKinetic .d2 R (fun _ => (1 : ℝ)) f = R ^ 2 * kinetic .d2 Finset.univ f :=
  Outside.weightedKinetic_one R f

lemma weightedOccupation_const_one (f : CWave .d2 L) :
    Absorb.ZCase.weightedOccupation (fun _ => (1 : ℝ)) f = occupation .d2 Finset.univ f := by
  change Outside.weightedOccupation (fun _ => (1 : ℝ)) f = occupation .d2 Finset.univ f
  unfold Outside.weightedOccupation Outside.siteOccupation occupation
  simp_rw [one_pow, one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.inter_univ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma weightedOccupation_le_occupation_univ (φ : Sites .d2 L → ℝ)
    (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) (f : CWave .d2 L) :
    Absorb.ZCase.weightedOccupation φ f ≤ occupation .d2 Finset.univ f := by
  rw [← weightedOccupation_const_one f]
  change Outside.weightedOccupation φ f ≤ Outside.weightedOccupation (fun _ => (1 : ℝ)) f
  unfold Outside.weightedOccupation
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (Outside.siteOccupation_nonneg x f)
  have hx := hφ x
  nlinarith [hx.1, hx.2]

lemma scalePair_const_one_localTrace (p : Pair .d2 L)
    (h : ∀ _x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) (B : Region .d2 L) :
    (Absorb.scalePair p (fun _ => (1 : ℝ)) h).localTrace B = p.localTrace B := by
  change (Outside.scalePair p (fun _ => (1 : ℝ)) h).localTrace B = p.localTrace B
  rw [Outside.scalePair_localTrace p (fun _ => (1 : ℝ)) h B]
  unfold Pair.localTrace
  refine Finset.sum_congr rfl fun x _ => by simp

lemma scalePair_const_one_qbar (p : Pair .d2 L)
    (h : ∀ _x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R : ℝ) (Y : Region .d2 L) :
    (Absorb.scalePair p (fun _ => (1 : ℝ)) h).qbar W R Y = p.qbar W R Y := by
  have hF : (Absorb.scalePair p (fun _ => (1 : ℝ)) h).F = p.F := by
    ext a b
    change (Outside.scalePair p (fun _ => (1 : ℝ)) h).F a b = p.F a b
    rw [Outside.scalePair_F_apply p (fun _ => (1 : ℝ)) h a.1 a.2 b]
    simp
  have hline : ∀ z, (Absorb.scalePair p (fun _ => (1 : ℝ)) h).line z = p.line z := fun _ => rfl
  unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted Pair.bondForm Pair.deltaColumn
  simp_rw [hF, hline]

private lemma partSingleMean2D_const {p' l' : ℕ} [NeZero p'] {ψ : CWave .d2 L}
    (hunit : nsq ψ = 1) (c : ℝ) :
    partSingleMean2DC p' l' ψ (fun _ _ => c) = c := by
  have hP : ∀ P : PartDraw .d2 L p' l',
      (∫ ω, partSpinLabelWeight P ψ ω * c
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p')) = c := fun P => by
    rw [integral_mul_const, (integral_partSpinLabelWeight P ψ).2,
      hunit, one_mul]
  change (uniformLaw (PartDraw .d2 L p' l')).mean (fun P =>
      ∫ ω, partSpinLabelWeight P ψ ω * c
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p')) = c
  rw [show (fun P : PartDraw .d2 L p' l' =>
      ∫ ω, partSpinLabelWeight P ψ ω * c
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p')) = fun _ => c from funext hP]
  exact (uniformLaw _).mean_const c

/-- Global `Z = Finset.univ` no-reading trace loss bound on `PartDraw .d2 L p' l'` (for ANY wave `ψ`). -/
lemma partSingleMean2D_univ_traceLoss_le {q p' l' : ℕ} [NeZero p']
    (D : Grid .d2 L q) (hp' : CellParams L p' l') (h2l' : 2 * l' ≤ q)
    (hL_big : 100 * l' + 6 < L) {τ R : ℝ} (hτ : 0 < τ) (hR : 0 < R) (ψ : CWave .d2 L) :
    partSingleMean2DC p' l' ψ (fun P ω =>
      (partRawPair P ψ ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) ≤
      (partLossConst / τ ^ 2) * ((l' : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ) := by
  have h := partSingleMean2D_weighted_traceLoss_le D
    (J := 1) (b := 1) (M := 0) (u := fun _ => Kind.unread) (allowed_unread D 1 1 ψ)
    hp' h2l' hL_big hτ hR (fun _ => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩)
  dsimp only at h
  rw [nonVoidZone_unread D.positive, weightedKinetic_const_one] at h
  have hcongr : (fun (P : PartDraw .d2 L p' l') ω =>
      (Absorb.scalePair (partRawPair P ψ ω) (fun _ => (1 : ℝ))
        (fun _ => ⟨zero_le_one, le_rfl⟩)).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) =
      fun P ω => (partRawPair P ψ ω).localTrace
        (partNoReadRegion τ P Finset.univ ω)ᶜ := by
    funext P ω; exact scalePair_const_one_localTrace _ _ _
  rwa [hcongr] at h

/-- Global `Z = Finset.univ`, `I = ∅` Step 1 exterior exchange bound on `PartDraw .d2 L p' l'`. -/
lemma partSingleMean2D_univ_exchange_step1 {q p' l' : ℕ} [NeZero p']
    (hEven : IsEvenTorusSize L) (D : Grid .d2 L q) (hp' : CellParams L p' l')
    (h2l' : 2 * l' ≤ q) (h4l' : 4 * l' + 1 < L) {τ R : ℝ} (hτ : 0 ≤ τ) (hR : 0 < R)
    (ψ : CWave .d2 L) :
    partSingleMean2DC p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2) ≤
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
        singlets .d2 Finset.univ ψ) / R ^ 2 +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) * nsq ψ := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hnv_c : Outside.nonVoidCubes .d2 L q (fun _ => Kind.unread) = corners .d2 L q := by
    ext z; simp [Outside.nonVoidCubes]
  have hrim_empty : rim .d2 (∅ : Region .d2 L) ∪ rim .d2 (∅ : Region .d2 L)ᶜ = ∅ := by
    ext x
    simp [rim, boundary]
  have hstep1 := partSingleMean2D_exterior_exchange_step1_2d
    hEven D hp' (τ := τ) (A := 0) (u := fun _ => Kind.unread)
    h2l' hqL h4l' hτ le_rfl (∅ : Region .d2 L) (corners .d2 L q) ∅
    (by rw [hnv_c])
    (by
      rw [nonVoidZone_unread D.positive, Finset.compl_empty, Finset.univ_inter]
      intro x _
      exact Finset.mem_biUnion.mpr ⟨Outside.siteCorner q x, Outside.siteCorner_mem_corners D.positive x,
        Outside.cube_subset_enlarged (Outside.siteCorner_mem_corners D.positive x)
          (Outside.mem_cube_siteCorner D.positive x)⟩)
    (Finset.empty_subset _)
    (fun x hx => by rw [hrim_empty] at hx; exact (Finset.notMem_empty x hx).elim)
    (fun z hz => (Finset.notMem_empty z hz).elim)
    ψ
  dsimp only at hstep1
  rw [nonVoidZone_unread D.positive, Finset.compl_empty] at hstep1
  simp only [Finset.inter_univ, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hstep1
  -- Rewrite `(q : ℝ)^2 * |corners| = |univ| = L^2` and `8 * L = (8 / L) * L^2`
  have hcard_c : ((corners .d2 L q).card : ℝ) * (q : ℝ) ^ 2 = ((Finset.univ : Region .d2 L).card : ℝ) := by
    have hmul := card_corners_mul_s1_sq hR D.positive D.divides
    unfold vol at hmul
    have hR2 : (0 : ℝ) < R ^ 2 := sq_pos_of_pos hR
    have h1 : ((corners .d2 L q).card : ℝ) * ((q : ℝ) ^ 2 / R ^ 2) =
        ((Finset.univ : Region .d2 L).card : ℝ) / R ^ 2 := by
      simpa [div_pow, Dim.toNat] using hmul
    have h2 := congrArg (· * R ^ 2) h1
    field_simp [hR2.ne'] at h2
    linarith
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hcard_univ : ((Finset.univ : Region .d2 L).card : ℝ) = (L : ℝ) ^ 2 := by
    rw [Finset.card_univ, card_site]
    simp [Dim.toNat]
  have hdiv_lhs : partSingleMean2DC p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2) =
      (1 / R ^ 2) * partSingleMean2DC p' l' ψ (fun P ω =>
        exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ)) := by
    rw [← partSingleMean2D_scale]
    congr 1; funext P ω; ring
  rw [hdiv_lhs]
  have hR2 : (0 : ℝ) < R ^ 2 := sq_pos_of_pos hR
  have hmul := mul_le_mul_of_nonneg_left (show
    partSingleMean2DC p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ)) ≤
    exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
      singlets .d2 Finset.univ ψ +
    step1ExConst2D * ((τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 *
      ((corners .d2 L q).card : ℝ)) * nsq ψ + 8 * (L : ℝ) * nsq ψ by linarith only [hstep1])
    (show (0 : ℝ) ≤ 1 / R ^ 2 by positivity)
  have hvol_eq : vol .d2 R (Finset.univ : Region .d2 L) =
      ((Finset.univ : Region .d2 L).card : ℝ) / R ^ 2 := rfl
  have hrhs_eq : (1 / R ^ 2) * (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
      singlets .d2 Finset.univ ψ +
      step1ExConst2D * ((τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 *
        ((corners .d2 L q).card : ℝ)) * nsq ψ + 8 * (L : ℝ) * nsq ψ) =
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
        singlets .d2 Finset.univ ψ) / R ^ 2 +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) * nsq ψ := by
    rw [hvol_eq]
    have hq_c : (q : ℝ) ^ 2 * ((corners .d2 L q).card : ℝ) = ((Finset.univ : Region .d2 L).card : ℝ) := by
      linarith [hcard_c]
    rw [mul_assoc _ ((q : ℝ) ^ 2), hq_c, hcard_univ]
    field_simp [hR2.ne', hL_pos.ne']
    ring
  linarith only [hmul, hrhs_eq]

/-- Uniform `O(1)` kinetic-energy constant `C_kin = 2 + (κ + 1) * ρ_*` for global reference states. -/
def C_kin_ref : ℝ := 2 + (kappaConst .d2 + 1) * rhoStarConst .d2

lemma C_kin_ref_pos : 0 < C_kin_ref := by
  unfold C_kin_ref
  have := Sec1.kappaConst_pos .d2
  have := Sec1.rhoStarConst_pos .d2
  positivity

/-- Global kinetic-energy bound `R² * kinetic .d2 univ ψ ≤ C_kin_ref * vol univ` for any normalized
state `ψ` with `surfaceEnergy .d2 R (R² * m) univ ψ ≤ vol univ`, `occupation ≤ ρ_* * vol`,
and `R² * m ≤ κ + 1`. -/
lemma kinetic_univ_le_of_surfaceEnergy {q p' l' : ℕ} [NeZero p']
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (D : Grid .d2 L q) (hp' : CellParams L p' l')
    (h2l' : 2 * l' ≤ q) (h4l' : 4 * l' + 1 < L) {τ R m : ℝ} (hτ : 0 ≤ τ) (hR : 0 < R)
    (herr1 : step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ) ≤ 1)
    (hm : R ^ 2 * m ≤ kappaConst .d2 + 1)
    {ψ : CWave .d2 L} (hunit : nsq ψ = 1)
    (hocc : occupation .d2 Finset.univ ψ ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L))
    (hE : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ ≤ vol .d2 R (Finset.univ : Region .d2 L)) :
    R ^ 2 * kinetic .d2 Finset.univ ψ ≤ C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L) := by
  have hex := partSingleMean2D_univ_exchange_step1 hEven D hp' h2l' h4l' hτ hR ψ
  have hmean_nn : 0 ≤ partSingleMean2DC p' l' ψ (fun P ω =>
      exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2) := by
    unfold partSingleMean2DC Law.mean
    refine Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
      (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P _ ω) ?_)
    have h_ex : 0 < exchangeDensity 2 := Sec1.exchangeDensity_pos .d2
    positivity
  have hvol_nn : 0 ≤ vol .d2 R (Finset.univ : Region .d2 L) := by unfold vol; positivity
  rw [hunit, mul_one, mul_one] at hex
  have hex_lb : -vol .d2 R (Finset.univ : Region .d2 L) ≤
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 := by
    have h1 : (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) ≤ 1 * vol .d2 R (Finset.univ : Region .d2 L) :=
      mul_le_mul_of_nonneg_right herr1 hvol_nn
    linarith only [hex, hmean_nn, h1]
  have hsurf_eq : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ =
      R ^ 2 * kinetic .d2 Finset.univ ψ +
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 -
      (R ^ 2 * m) * occupation .d2 Finset.univ ψ := by
    rw [surfaceEnergy_univ_eq_localGrand hL4]
    unfold localGrand
    rw [hunit, mul_one]
    simp only [Dim.toNat]
    ring
  have hocc_nn : 0 ≤ occupation .d2 Finset.univ ψ := by
    unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hm_occ : (R ^ 2 * m) * occupation .d2 Finset.univ ψ ≤
      (kappaConst .d2 + 1) * rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L) := by
    have hκ_nn : 0 ≤ kappaConst .d2 + 1 := by have := Sec1.kappaConst_pos .d2; linarith
    calc (R ^ 2 * m) * occupation .d2 Finset.univ ψ
        ≤ (kappaConst .d2 + 1) * occupation .d2 Finset.univ ψ :=
          mul_le_mul_of_nonneg_right hm hocc_nn
      _ ≤ (kappaConst .d2 + 1) * (rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L)) :=
          mul_le_mul_of_nonneg_left hocc hκ_nn
      _ = _ := by ring
  unfold C_kin_ref
  linarith only [hE, hsurf_eq, hex_lb, hm_occ]

end GlobalUnreadHelpers

/-! ### Part 2: Master global excess + `D_chiC 1` upper bound on `PartDraw .d2 L p' l'` -/

section GlobalExcessMaster

variable {L : ℕ} [NeZero L]

/-- Exact global trace split on `Finset.univ`:
`𝔼[pt.localTrace univ] + 𝔼[p_raw.localTrace Ωᶜ] = occupation .d2 univ ψ`. -/
lemma partSingleMean2D_univ_trace_split {p' l' : ℕ} [NeZero p']
    (τ : ℝ) (W : Window) (R μ : ℝ) (ψ : CWave .d2 L) :
    partSingleMean2DC p' l' ψ (fun P ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) ψ ω).localTrace Finset.univ) +
    partSingleMean2DC p' l' ψ (fun P ω =>
      (partRawPair P ψ ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) =
    occupation .d2 Finset.univ ψ := by
  let φ_C := ψ
  let one : Sites .d2 L → ℝ := fun _ => 1
  let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hi1 : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  have hi2 : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Ω₀ᶜ)
      fun Ω₀ => ((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Ω₀ᶜ).1).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  rw [← partSingleMean2D_add ψ _ _ hi1 hi2]
  have hpt : (fun (P : PartDraw .d2 L p' l') ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ +
      (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) =
      fun P ω => (partRawPair P φ_C ω).localTrace Finset.univ := by
    funext P ω
    let Ω := partNoReadRegion τ P Finset.univ ω
    unfold Pair.localTrace
    have hdiag : ∀ x : Sites .d2 L,
        ∑ i : Fin 2, ((partTruncPair P Ω φ_C ω).Γ (x, i) (x, i)).re =
          if x ∈ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 := fun x => by
      by_cases hx : x ∈ Ω
      · rw [ite_eq_left hx]
        refine Finset.sum_congr rfl fun i _ => congrArg Complex.re ?_
        rw [partTruncPair_Γ_apply, ite_eq_left ⟨hx, hx⟩, partRawPair_Γ]
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [partTruncPair_Γ_apply, ite_eq_right (fun h => hx h.1), Complex.zero_re]
    have hsum1 : (∑ x : Sites .d2 L, ∑ i : Fin 2, ((partTruncPair P Ω φ_C ω).Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d2 L, if x ∈ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 :=
      Finset.sum_congr rfl fun x _ => hdiag x
    have hc_eq : (∑ x ∈ Ωᶜ, ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d2 L, if x ∉ Ω then ∑ i : Fin 2, ((partRawPair P φ_C ω).Γ (x, i) (x, i)).re else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp
    rw [hsum1, hc_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hpt]
  exact partSingleMean2D_rawPair_localTrace Finset.univ ψ

/-- **Master finite-volume global excess + `D_chiC 1` upper bound** on `PartDraw .d2 L p' l'`:
for any normalized wave `ψ`, any `δ' > 0`, and any `(p', l')`, combines:
- exact `Pair.excess` expansion on `Finset.univ`,
- `qbar_scalePair_partTruncPair_le_partRawPair_2d`,
- `partSingleMean2D_univ_traceLoss_le`,
- `partSingleMean2D_univ_exchange_step1`, and
- `surfaceEnergy_univ_eq_localGrand`. -/
theorem partSingleMean2D_univ_excess_add_D_chi_le {q p' l' : ℕ} [NeZero p']
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (D : Grid .d2 L q) (hp' : CellParams L p' l')
    (h2l' : 2 * l' ≤ q) (hL_big : 100 * l' + 6 < L)
    (W : Window) {τ R μ m δ' : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hδ' : 0 < δ')
    {ψ : CWave .d2 L} (hunit : nsq ψ = 1) :
    let φ_C := ψ
    let one : Sites .d2 L → ℝ := fun _ => 1
    let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
    let loss_bd := (partLossConst / τ ^ 2) * ((l' : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ)
    partSingleMean2DC p' l' ψ (fun P ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) +
      (1 + δ') * D_chiC p' l' W R one hone ψ ≤
      surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ +
      δ' * (R ^ 2 * kinetic .d2 Finset.univ ψ) +
      (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_bd +
      |R ^ 2 * m - R ^ 2 * μ| * occupation .d2 Finset.univ ψ +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) := by
  intro φ_C one hone loss_bd
  have h4l' : 4 * l' + 1 < L := by omega
  let E_qbar := partSingleMean2DC p' l' ψ (fun P ω =>
    (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ)
  let E_tr := partSingleMean2DC p' l' ψ (fun P ω =>
    (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ)
  let E_ex := partSingleMean2DC p' l' ψ (fun P ω =>
    exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2)
  let E_loss := partSingleMean2DC p' l' ψ (fun P ω =>
    (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
  let E_raw := partSingleMean2DC p' l' ψ (fun P ω =>
    (partRawPair P φ_C ω).qbar W R Finset.univ)
  -- 1. Exact expansion of `𝔼[pt.excess W R μ univ]`
  have hi_tr : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  have hi_qbar : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).2.2.1).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_qbar])
  have hi_ex : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * (Ω₀.card : ℝ) / R ^ 2))
      fun Ω₀ => ((integral_partSpinLabelWeight P φ_C).1.mul_const _)
  have hexcess_eq : partSingleMean2DC p' l' ψ (fun P ω =>
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) =
      E_qbar - (R ^ 2 * μ) * E_tr + E_ex := by
    have hrew : (fun (P : PartDraw .d2 L p' l') ω =>
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) =
        fun P ω =>
          ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ -
            (R ^ 2 * μ) * (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).localTrace Finset.univ) +
          exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2 := by
      funext P ω
      unfold Pair.excess
      rw [partTruncPair_Ω, Finset.inter_univ]; rfl
    rw [hrew,
      partSingleMean2D_add ψ _ _
        (fun P => ((hi_qbar P).sub ((hi_tr P).const_mul (R ^ 2 * μ))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.sub_apply]; ring))
        hi_ex,
      partSingleMean2D_sub ψ _ _ hi_qbar
        (fun P => ((hi_tr P).const_mul (R ^ 2 * μ)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
      partSingleMean2D_scale ψ (R ^ 2 * μ)]
  -- 2. Truncation bound `E_qbar ≤ (1 + δ') * E_raw + 8 * (1 + 1 / δ') * (R / W.s)^2 * E_loss`
  have hi_raw : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        ((1 + δ') * (partRawPair P φ_C ω).qbar W R Finset.univ))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    (((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Finset.univ).2.2.1).const_mul (1 + δ')).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_qbar]; ring)
  have hi_loss : ∀ P : PartDraw .d2 L p' l',
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
    ((integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Ω₀ᶜ)
      fun Ω₀ => ((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Ω₀ᶜ).1).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])).const_mul
          (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2)).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
  have htrunc : E_qbar ≤ (1 + δ') * E_raw + 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * E_loss := by
    have hm := partSingleMean2D_mono ψ
      (fun P ω => (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).qbar W R Finset.univ)
      (fun P ω => (1 + δ') * (partRawPair P φ_C ω).qbar W R Finset.univ +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
          (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
      hi_qbar
      (fun P => ((hi_raw P).add (hi_loss P)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
      (fun P ω => by
        have h := qbar_scalePair_partTruncPair_le_partRawPair_2d W R hδ' P
          (partNoReadRegion τ P Finset.univ ω) φ_C ω one hone
        rwa [scalePair_const_one_qbar, scalePair_const_one_qbar, scalePair_const_one_localTrace] at h)
    rwa [partSingleMean2D_add ψ _ _ hi_raw hi_loss, partSingleMean2D_scale, partSingleMean2D_scale] at hm
  -- 3. Exact `D_chiC` identity `E_raw = R^2 * kinetic univ ψ - D_chiC 1 ψ`
  have hDchi_eq : E_raw = R ^ 2 * kinetic .d2 Finset.univ ψ - D_chiC p' l' W R one hone ψ := by
    have hdef : D_chiC p' l' W R one hone ψ =
        Absorb.ZCase.weightedKinetic .d2 R one ψ -
          partSingleMean2DC p' l' ψ (fun P ω =>
            (Absorb.scalePair (partRawPair P φ_C ω) one hone).qbar W R Finset.univ) := rfl
    rw [weightedKinetic_const_one] at hdef
    have hq_eq : partSingleMean2DC p' l' ψ (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) one hone).qbar W R Finset.univ) = E_raw :=
      congrArg (partSingleMean2DC p' l' ψ) (funext fun P => funext fun ω => scalePair_const_one_qbar _ _ _ _ _)
    rw [hq_eq] at hdef
    linarith only [hdef]
  -- 4. Trace loss, Step 1 exchange, and `surfaceEnergy` identity
  have hloss_le : E_loss ≤ loss_bd :=
    partSingleMean2D_univ_traceLoss_le D hp' h2l' hL_big hτ hR ψ
  have hloss_nn : 0 ≤ E_loss := by
    unfold E_loss partSingleMean2DC Law.mean
    exact Finset.sum_nonneg fun P _ => mul_nonneg ((uniformLaw _).nonnegative P)
      (integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P _ ω)
        (Pair.localTrace_nonneg _ _))
  have htr_split : E_tr + E_loss = occupation .d2 Finset.univ ψ :=
    partSingleMean2D_univ_trace_split τ W R μ ψ
  have hex_le : E_ex ≤
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) := by
    have h := partSingleMean2D_univ_exchange_step1 hEven D hp' h2l' h4l' hτ.le hR ψ
    rwa [hunit, mul_one, mul_one] at h
  have hsurf_eq : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ =
      R ^ 2 * kinetic .d2 Finset.univ ψ +
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) -
        singlets .d2 Finset.univ ψ) / R ^ 2 -
      (R ^ 2 * m) * occupation .d2 Finset.univ ψ := by
    rw [surfaceEnergy_univ_eq_localGrand hL4]
    unfold localGrand
    rw [hunit, mul_one]
    simp only [Dim.toNat]
    ring
  have hocc_nn : 0 ≤ occupation .d2 Finset.univ ψ := by
    unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hdiff_m : (R ^ 2 * m - R ^ 2 * μ) * occupation .d2 Finset.univ ψ ≤
      |R ^ 2 * m - R ^ 2 * μ| * occupation .d2 Finset.univ ψ :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hocc_nn
  have hμ_loss : (R ^ 2 * μ) * E_loss ≤ max 0 (R ^ 2 * μ) * loss_bd := by
    calc (R ^ 2 * μ) * E_loss
        ≤ max 0 (R ^ 2 * μ) * E_loss := mul_le_mul_of_nonneg_right (le_max_right _ _) hloss_nn
      _ ≤ max 0 (R ^ 2 * μ) * loss_bd := mul_le_mul_of_nonneg_left hloss_le (le_max_left _ _)
  have hws_loss : 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * E_loss ≤
      8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_bd :=
    mul_le_mul_of_nonneg_left hloss_le (by positivity)
  have htr_term : -(R ^ 2 * μ * E_tr) =
      -(R ^ 2 * m) * occupation .d2 Finset.univ ψ +
      (R ^ 2 * m - R ^ 2 * μ) * occupation .d2 Finset.univ ψ + (R ^ 2 * μ) * E_loss := by
    have hEtr : E_tr = occupation .d2 Finset.univ ψ - E_loss := by linarith only [htr_split]
    rw [hEtr]; ring
  rw [hDchi_eq] at htrunc
  rw [hexcess_eq]
  linarith only [htr_term, htrunc, hex_le, hsurf_eq, hdiff_m, hμ_loss, hws_loss,
    show (1 + δ') * (R ^ 2 * kinetic .d2 Finset.univ ψ - D_chiC p' l' W R one hone ψ) +
        (1 + δ') * D_chiC p' l' W R one hone ψ =
      R ^ 2 * kinetic .d2 Finset.univ ψ + δ' * (R ^ 2 * kinetic .d2 Finset.univ ψ) by ring,
    show (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_bd =
      8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_bd + max 0 (R ^ 2 * μ) * loss_bd by ring]

end GlobalExcessMaster

/-! ### Part 3: Global `nuBad2DC`, `nuD2DC`, and `nuEmpty2DC` bounds on the reference state `Φ` -/

section GlobalNuBounds

variable {L : ℕ} [NeZero L]

lemma badCharge_univ_le_sum_charge {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    {R w : ℝ} (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (W : Window) (η C₂ : ℝ) (p : Pair .d2 L) :
    K.badCharge η p Finset.univ ≤ ∑ Q ∈ corners .d2 L q, K.charge W η C₂ q p Q := by
  have hpart : K.inside (Finset.univ : Region .d2 L) =
      (corners .d2 L q).biUnion fun Q => K.inside (cube q Q) := by
    ext c
    simp only [Cells.inside, Finset.mem_filter, Finset.subset_univ, and_true, Finset.mem_biUnion]
    constructor
    · intro hc
      refine ⟨Outside.siteCorner q c, Outside.siteCorner_mem_corners hq c, hc, ?_⟩
      intro x hx
      have hcz : c ∈ corners .d2 L K.k := by
        rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
        simpa [hk0] using hz
      -- `K.box c ⊆ cube q (siteCorner q c)` since `K.k ∣ q` and `c` is a `K.k`-corner
      rw [cube, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j => ?_⟩
      have hxj : (x j - c j).val < K.k := (Finset.mem_filter.mp hx).2 j
      have hck : K.k ∣ (c j).val := (Finset.mem_filter.mp hcz).2 j
      have hq_div : ((c j).val / q) * q ≤ (c j).val := Nat.div_mul_le_self _ _
      have hrem_lt : (c j).val % q < q := Nat.mod_lt _ hq
      have hrem_dvd : K.k ∣ (c j).val % q := by
        have h1 : (c j).val = q * ((c j).val / q) + (c j).val % q := (Nat.div_add_mod _ _).symm
        exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hkq _)).mp (h1 ▸ hck)
      have hsum_lt_q : (c j).val % q + (x j - c j).val < q := by
        rcases hrem_dvd with ⟨a, ha⟩
        rcases hkq with ⟨b, hb⟩
        have hab : a < b := by
          by_contra hge
          have : b * K.k ≤ a * K.k := Nat.mul_le_mul_right K.k (Nat.le_of_not_lt hge)
          have : q ≤ (c j).val % q := by linarith [show q = b * K.k by linarith, show (c j).val % q = a * K.k by linarith]
          omega
        have : a * K.k + (x j - c j).val < b * K.k := by nlinarith
        linarith
      have hsum_lt_L : (c j).val % q + (x j - c j).val < L := by
        have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
        omega
      have hdiff : x j - Outside.siteCorner q c j =
          ((((c j).val % q + (x j - c j).val : ℕ) : ZMod L)) := by
        have hdiv : ((c j).val : ZMod L) =
            ((((c j).val / q) * q : ℕ) : ZMod L) + (((c j).val % q : ℕ) : ZMod L) := by
          rw [← Nat.cast_add, mul_comm ((c j).val / q) q, Nat.div_add_mod]
        rw [ZMod.natCast_zmod_val] at hdiv
        have hx_cast : x j - c j = (((x j - c j).val : ℕ) : ZMod L) := (ZMod.natCast_zmod_val _).symm
        push_cast
        dsimp only [Outside.siteCorner]
        linear_combination hdiv + hx_cast
      rw [hdiff, ZMod.val_natCast_of_lt hsum_lt_L]
      exact hsum_lt_q
    · rintro ⟨_, _, hc, _⟩; exact hc
  have hdisj : ((corners .d2 L q) : Set (Sites .d2 L)).PairwiseDisjoint
      (fun Q => K.inside (cube q Q)) := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    change Disjoint (K.inside (cube q Q₁)) (K.inside (cube q Q₂))
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    have hmem : c ∈ K.box c := by
      simp only [Cells.box, cube, Finset.mem_filter, Finset.mem_univ, true_and, sub_self,
        ZMod.val_zero]
      intro _; exact K.pos
    have h1 : c ∈ cube q Q₁ := (Finset.mem_filter.mp hc₁).2 hmem
    have h2 : c ∈ cube q Q₂ := (Finset.mem_filter.mp hc₂).2 hmem
    exact hne ((Whitney.eq_cornerOf_of_mem_cube hL hQ₁ h1).trans
      (Whitney.eq_cornerOf_of_mem_cube hL hQ₂ h2).symm)
  have hbad_sum : K.badCharge η p Finset.univ =
      ∑ Q ∈ corners .d2 L q, K.badCharge η p (cube q Q) := by
    unfold Cells.badCharge
    rw [hpart, Finset.sum_biUnion hdisj]
  rw [hbad_sum]
  refine Finset.sum_le_sum fun Q hQ => ?_
  have hmono : K.badCharge η p (cube q Q) ≤ K.badCharge η p (enlarged .d2 L q Q) := by
    unfold Cells.badCharge
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by
      split_ifs
      · exact add_nonneg zero_le_one (Pair.localTrace_nonneg _ _)
      · exact le_rfl)
    intro c hc
    rw [Cells.inside, Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans (Outside.cube_subset_enlarged hQ)⟩
  unfold Cells.charge
  linarith [le_max_left (0 : ℝ) (p.q W R (enlarged .d2 L q Q) - C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat)]

/-- Finite-volume bound on `partSingleMean2DC p l ψ (untruncBadCharge K (2*η) ... univ)` for a single
translated reference state `ψ`, from `CubeBudget` + `Theorem_3_1_Physical` + `part_untruncBadCharge_pointwise_le`. -/
lemma per_shift_untruncBadCharge_le {q p l : ℕ} [NeZero p]
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (D : Grid .d2 L q) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L)
    (W : Window) {R w τ η μ m C₂ b cT c_pay c_cell ξ_T δ' ε_E : ℝ}
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (hR : 0 < R) (hw : 0 < w) (hwR : 1 ≤ w * R) (hτ : 0 < τ) (hη : 0 < η)
    (hcT : 0 < cT) (hc_cell : 0 < c_cell) (hδ' : 0 < δ')
    {T : Pair .d2 L → Sites .d2 L → ℝ}
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT c_pay c_cell ξ_T T)
    {ψ : CWave .d2 L} (hunit : nsq ψ = 1)
    (hE : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ ≤ ε_E * vol .d2 R (Finset.univ : Region .d2 L))
    (hkin : R ^ 2 * kinetic .d2 Finset.univ ψ ≤ C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L))
    (hocc : occupation .d2 Finset.univ ψ ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L))
    {D_lb : ℝ}
    (hD_lb : -D_lb * vol .d2 R (Finset.univ : Region .d2 L) ≤
      D_chiC p l W R (fun _ => (1 : ℝ)) (fun _ => ⟨zero_le_one, le_rfl⟩) ψ) :
    let φ_C := ψ
    let V := vol .d2 R (Finset.univ : Region .d2 L)
    let loss_coef := (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref
    let ex_err := ε_E + ξ_T + (1 + δ') * D_lb + δ' * C_kin_ref +
      (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
      |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
      (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ))
    partSingleMean2DC p l ψ (fun P ω =>
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P φ_C ω) Finset.univ) ≤
      (ex_err / (cT * c_cell) +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) * loss_coef) * V := by
  intro φ_C V loss_coef ex_err
  have hV_nn : 0 ≤ V := by unfold V vol; positivity
  -- Pointwise lower bound `cT * c_cell * K.badCharge η pt univ - ξ_T * V ≤ pt.excess W R μ univ`
  have hpt_bud : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
      cT * c_cell * K.badCharge η
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω) Finset.univ - ξ_T * V ≤
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ := by
    intro P ω
    let pt := partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω
    have h1 := badCharge_univ_le_sum_charge D.positive D.divides K hkq hk0 W η C₂ pt
    have h2 : c_cell * ∑ Q ∈ corners .d2 L q, K.charge W η C₂ q pt Q ≤
        ∑ Q ∈ corners .d2 L q, T pt Q := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun Q hQ => hcb.charge_le () pt Q hQ
    have h3 := hcb.sum_le_excess pt
    have h4 : cT * (c_cell * K.badCharge η pt Finset.univ) ≤
        cT * ∑ Q ∈ corners .d2 L q, T pt Q :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hc_cell.le).trans h2) hcT.le
    linarith only [h3, h4]
  -- Pointwise `untruncBadCharge` bound
  have hpt_untrunc : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (partRawPair P φ_C ω) Finset.univ ≤
      (1 / (cT * c_cell)) *
        ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ +
          ξ_T * V) +
      (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ := by
    intro P ω
    have h1 := part_untruncBadCharge_pointwise_le hR hw hwR (by positivity : 0 < 2 * η)
      K P (partNoReadRegion τ P Finset.univ ω) Finset.univ φ_C ω
    dsimp only at h1
    rw [show 2 * η / 2 = η by ring] at h1
    have hsub_tr : (partRawPair P φ_C ω).localTrace
        (thicken .d2 (21 * w * R) (Finset.univ : Region .d2 L) \
          partNoReadRegion τ P Finset.univ ω) ≤
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ := by
      refine Pair.localTrace_mono _ fun x hx => ?_
      rw [Finset.mem_sdiff] at hx
      exact Finset.mem_compl.mpr hx.2
    have hcb_nn : 0 ≤ (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) := by
      have := Outside.one_le_cellBadConst .d2 hw.le (by positivity : 0 < 2 * η); positivity
    have h2 := hpt_bud P ω
    have hcc : 0 < cT * c_cell := mul_pos hcT hc_cell
    have hbad_le : K.badCharge η (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω) Finset.univ ≤
        (1 / (cT * c_cell)) *
          ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ +
            ξ_T * V) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hcc]
      linarith only [h2]
    linarith only [h1, hbad_le, mul_le_mul_of_nonneg_left hsub_tr hcb_nn]
  -- Integrability & taking `partSingleMean2DC p l ψ`
  let one : Sites .d2 L → ℝ := fun _ => 1
  let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hi_ub : ∀ P : PartDraw .d2 L p l,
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
      · have htr_le : (partRawPair P φ_C ω).localTrace (K.large z) ≤ (torusSites .d2 L : ℝ) := by
          have h1 := localTrace_le_card_2d (partRawPair P φ_C ω) (K.large z)
          have h2 : (K.large z).card ≤ torusSites .d2 L := by
            simpa [Finset.card_univ, card_site, torusSites] using Finset.card_le_card (Finset.subset_univ (K.large z))
          exact h1.trans (Nat.cast_le.mpr h2)
        linarith
      · positivity
    have hconst : ∑ _z ∈ K.origins, (1 + (torusSites .d2 L : ℝ)) =
        (K.origins.card : ℝ) * (1 + (torusSites .d2 L : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith only [hle, hconst]
  have hi_ex : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
    have hq := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).2.2.1
    have ht := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1
    have hv : Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) :=
      integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * (Ω₀.card : ℝ) / R ^ 2))
        fun Ω₀ => (integral_partSpinLabelWeight P φ_C).1.mul_const _
    refine ((hq.sub (ht.const_mul (R ^ 2 * μ))).add hv).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [scalePair_const_one_qbar, scalePair_const_one_localTrace]
    unfold Pair.excess
    rw [partTruncPair_Ω, Finset.inter_univ]
    change _ - _ + _ = partSpinLabelWeight P φ_C ω * (_ - _ + exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2)
    ring
  have hi_const : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω * (ξ_T * V))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P =>
    (integral_partSpinLabelWeight P φ_C).1.mul_const _
  have hi_loss : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P =>
    integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Ω₀ᶜ)
      fun Ω₀ => ((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Ω₀ᶜ).1).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  have hmean_const : partSingleMean2DC p l ψ (fun _ _ => ξ_T * V) = ξ_T * V :=
    partSingleMean2D_const hunit (ξ_T * V)
  have hmono := partSingleMean2D_mono ψ
    (fun P ω => Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
      (partRawPair P φ_C ω) Finset.univ)
    (fun P ω => (1 / (cT * c_cell)) *
      ((partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ +
        ξ_T * V) +
      (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
    hi_ub
    (fun P => ((((hi_ex P).add (hi_const P)).const_mul (1 / (cT * c_cell))).add
      ((hi_loss P).const_mul ((360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η)))).congr
      (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
    hpt_untrunc
  rw [partSingleMean2D_add ψ _ _
        (fun P => (((hi_ex P).add (hi_const P)).const_mul (1 / (cT * c_cell))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
        (fun P => ((hi_loss P).const_mul ((360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η))).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)),
      partSingleMean2D_scale ψ (1 / (cT * c_cell)),
      partSingleMean2D_add ψ _ _ hi_ex hi_const,
      hmean_const,
      partSingleMean2D_scale ψ ((360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η))] at hmono
  -- Substitute master excess bound and loss bound
  have hmaster := partSingleMean2D_univ_excess_add_D_chi_le hEven hL4 D hp h2l hL_big W
    (μ := μ) (m := m) hτ hR hδ' hunit
  dsimp only at hmaster
  have hloss_bd : (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ) ≤
      loss_coef * V := by
    have h1 := mul_le_mul_of_nonneg_left hkin (show 0 ≤ (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 by
      have := partLossConst_pos; positivity)
    dsimp only [loss_coef]
    linarith only [h1, show (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * (C_kin_ref * V) =
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * C_kin_ref * V by ring]
  have hE_loss_le : partSingleMean2DC p l ψ (fun P ω =>
      (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ) ≤ loss_coef * V :=
    (partSingleMean2D_univ_traceLoss_le D hp h2l hL_big hτ hR ψ).trans hloss_bd
  have hex_ub : partSingleMean2DC p l ψ (fun P ω =>
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) +
      ξ_T * V ≤ ex_err * V := by
    have hD_term := mul_le_mul_of_nonneg_left hD_lb (show (0 : ℝ) ≤ 1 + δ' by linarith)
    have hkin_term := mul_le_mul_of_nonneg_left hkin hδ'.le
    have hloss_term := mul_le_mul_of_nonneg_left hloss_bd
      (show (0 : ℝ) ≤ 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ) from
        add_nonneg (by positivity) (le_max_left _ _))
    have hocc_term := mul_le_mul_of_nonneg_left hocc (abs_nonneg (R ^ 2 * m - R ^ 2 * μ))
    dsimp only [ex_err]
    linarith only [hmaster, hE, hD_term, hkin_term, hloss_term, hocc_term,
      show (1 + δ') * (-D_lb * V) = -((1 + δ') * D_lb * V) by ring,
      show (ε_E + ξ_T + (1 + δ') * D_lb + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ))) * V =
        ε_E * V + ξ_T * V + (1 + δ') * D_lb * V + δ' * (C_kin_ref * V) +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * (loss_coef * V) +
        |R ^ 2 * m - R ^ 2 * μ| * (rhoStarConst .d2 * V) +
        (step1ExConst2D * (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) * V by ring]
  have hcc : 0 < cT * c_cell := mul_pos hcT hc_cell
  have h1 := mul_le_mul_of_nonneg_left hex_ub (show (0 : ℝ) ≤ 1 / (cT * c_cell) by positivity)
  have hcb_nn : 0 ≤ (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) := by
    have := Outside.one_le_cellBadConst .d2 hw.le (by positivity : 0 < 2 * η); positivity
  have h2 := mul_le_mul_of_nonneg_left hE_loss_le hcb_nn
  linarith only [hmono, h1, h2,
    show 1 / (cT * c_cell) * (ex_err * V) +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) * (loss_coef * V) =
      (ex_err / (cT * c_cell) +
        (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) * loss_coef) * V by ring]

/-- Finite-volume bound on `∑ Q ∈ corners .d2 L q, D_pos_physC p₁ l₁ q W R ψ Q` for a single
translated reference state `ψ`, from `CubeBudget` (`pt₁.excess ≥ -ξ_T * V`) +
`step4_excess_gain_part_2d` (`φ = 1`, `A = corners .d2 L q`) + `partSingleMean2D_univ_excess_add_D_chi_le`. -/
lemma per_shift_sum_D_pos_physC_le {q p₁ l₁ : ℕ} [NeZero p₁]
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (hL14 : 14 * q ≤ L)
    (D : Grid .d2 L q) (hp₁ : CellParams L p₁ l₁)
    (h2l₁ : 2 * l₁ ≤ q) (hL_big : 100 * l₁ + 6 < L)
    (W : Window) (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q)
    {R w τ η μ m C₂ b cT c_pay c_cell ξ_T δ' δ_rem C_n ε_E : ℝ}
    (K : Cells .d2 L R w)
    (hR : 0 < R) (hτ : 0 < τ) (hcT : 0 < cT)
    (hδ' : 0 < δ') (hδ_rem0 : 0 ≤ δ_rem) (hδ_rem1 : δ_rem ≤ 1)
    (hCn : 0 ≤ C_n) (hε_E0 : 0 ≤ ε_E) (hξ_T0 : 0 ≤ ξ_T)
    {T : Pair .d2 L → Sites .d2 L → ℝ}
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT c_pay c_cell ξ_T T)
    {ψ : CWave .d2 L} (hunit : nsq ψ = 1)
    (hE : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ ≤ ε_E * vol .d2 R (Finset.univ : Region .d2 L))
    (hkin : R ^ 2 * kinetic .d2 Finset.univ ψ ≤ C_kin_ref * vol .d2 R (Finset.univ : Region .d2 L))
    (hocc : occupation .d2 Finset.univ ψ ≤ rhoStarConst .d2 * vol .d2 R (Finset.univ : Region .d2 L))
    (hDrem : ∀ (A' : Finset (Sites .d2 L)), A' ⊆ corners .d2 L q →
      (∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂) →
      let χ_rem : Sites .d2 L → ℝ := partStep4Chi q A' none;
      let hrem : ∀ x, (1 : ℝ) * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
        simpa only [one_mul] using partStep4Chi_mem_Icc q A' none x;
      (-δ_rem) * (Absorb.ZCase.weightedKinetic .d2 R (fun x => (1 : ℝ) * χ_rem x) ψ +
          C_n * occupation .d2 Finset.univ ψ) ≤
        D_chiC p₁ l₁ W R (fun x => (1 : ℝ) * χ_rem x) hrem ψ) :
    let V := vol .d2 R (Finset.univ : Region .d2 L)
    let s₁ := (q : ℝ) / R
    let loss_coef := (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin_ref
    let top_err := ε_E + ξ_T + δ' * C_kin_ref +
      (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
      |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
      (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ))
    ∑ Q ∈ corners .d2 L q, D_pos_physC p₁ l₁ q W R ψ Q ≤
      441 * (top_err + δ_rem * C_kin_ref + (C_n * δ_rem) * rhoStarConst .d2 +
        (352 / s₁ ^ 2) * rhoStarConst .d2) * V := by
  intro V s₁ loss_coef top_err
  let φ_C := ψ
  let one : Sites .d2 L → ℝ := fun _ => 1
  let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  -- 1. Lower bound `-ξ_T * V ≤ 𝔼[pt₁.excess W R μ univ]` from `CubeBudget`
  have hpt_lb : ∀ (P : PartDraw .d2 L p₁ l₁) (ω : CellIndex .d2 p₁ → Label (Sites .d2 L)),
      -(ξ_T * V) ≤ (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ := by
    intro P ω
    let pt := partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω
    have hsum_nn : 0 ≤ ∑ a ∈ corners .d2 L q, T pt a :=
      Finset.sum_nonneg fun a ha => hcb.nonneg pt a ha
    have h3 := hcb.sum_le_excess pt
    nlinarith only [h3, hsum_nn, hcT]
  have hi_ex : ∀ P : PartDraw .d2 L p₁ l₁,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) := fun P => by
    have hq := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).2.2.1
    have ht := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1
    have hv : Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) :=
      integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * (Ω₀.card : ℝ) / R ^ 2))
        fun Ω₀ => (integral_partSpinLabelWeight P φ_C).1.mul_const _
    refine ((hq.sub (ht.const_mul (R ^ 2 * μ))).add hv).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [scalePair_const_one_qbar, scalePair_const_one_localTrace]
    unfold Pair.excess
    rw [partTruncPair_Ω, Finset.inter_univ]
    change _ - _ + _ = partSpinLabelWeight P φ_C ω * (_ - _ + exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2)
    ring
  have hex_lb : -(ξ_T * V) ≤ partSingleMean2DC p₁ l₁ ψ (fun P ω =>
      (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ) := by
    have hm := partSingleMean2D_mono ψ (fun _ _ => -(ξ_T * V)) _
      (fun P => (integral_partSpinLabelWeight P φ_C).1.mul_const _) hi_ex hpt_lb
    have hconst : partSingleMean2DC p₁ l₁ ψ (fun _ _ => -(ξ_T * V)) = -(ξ_T * V) :=
      partSingleMean2D_const hunit (-(ξ_T * V))
    rwa [hconst] at hm
  -- 2. Master excess upper bound → `(1 + δ') * D_chiC 1 ψ ≤ top_err * V`
  have hmaster := partSingleMean2D_univ_excess_add_D_chi_le hEven hL4 D hp₁ h2l₁ hL_big W
    (μ := μ) (m := m) hτ hR hδ' hunit
  dsimp only at hmaster
  have hloss_bd : (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * (R ^ 2 * kinetic .d2 Finset.univ ψ) ≤
      loss_coef * V := by
    have h1 := mul_le_mul_of_nonneg_left hkin (show 0 ≤ (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 by
      have := partLossConst_pos; positivity)
    dsimp only [loss_coef]
    linarith only [h1, show (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * (C_kin_ref * V) =
      (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * C_kin_ref * V by ring]
  have hD_ub : (1 + δ') * D_chiC p₁ l₁ W R one hone ψ ≤ top_err * V := by
    have hkin_term := mul_le_mul_of_nonneg_left hkin hδ'.le
    have hloss_term := mul_le_mul_of_nonneg_left hloss_bd
      (show (0 : ℝ) ≤ 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ) from
        add_nonneg (by positivity) (le_max_left _ _))
    have hocc_term := mul_le_mul_of_nonneg_left hocc (abs_nonneg (R ^ 2 * m - R ^ 2 * μ))
    dsimp only [top_err]
    linarith only [hmaster, hex_lb, hE, hkin_term, hloss_term, hocc_term,
      show (ε_E + ξ_T + δ' * C_kin_ref +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * loss_coef +
        |R ^ 2 * m - R ^ 2 * μ| * rhoStarConst .d2 +
        (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ))) * V =
        ε_E * V + ξ_T * V + δ' * (C_kin_ref * V) +
        (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 + max 0 (R ^ 2 * μ)) * (loss_coef * V) +
        |R ^ 2 * m - R ^ 2 * μ| * (rhoStarConst .d2 * V) +
        (step1ExConst2D * (τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) * V by ring]
  -- 3. Step 4 `step4_excess_gain_part_2d` with `φ = 1`, `A = corners .d2 L q`
  have hstep4 := step4_excess_gain_part_2d D hL14 W hα0 hα1 hst hR hδ_rem0 hδ_rem1
    (Finset.Subset.refl (corners .d2 L q)) one hone (fun _ _ _ _ => rfl) ψ hDrem
  dsimp only at hstep4
  rw [weightedKinetic_const_one] at hstep4
  have hocc_S3 : occupation .d2 (((corners .d2 L q).biUnion (neighborhood .d2 q 3)).biUnion (cube q)) ψ ≤
      occupation .d2 Finset.univ ψ := by
    unfold occupation
    refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_univ _))
  -- Note `D_chiC ≤ (1 + δ') * D_chiC` whenever `0 ≤ D_chiC`, or directly handle both signs!
  have hsum_nn : 0 ≤ ∑ Q ∈ corners .d2 L q, D_pos_physC p₁ l₁ q W R ψ Q :=
    Finset.sum_nonneg fun Q _ => D_pos_physC_nonneg p₁ l₁ q W R ψ Q
  have hV_nn : 0 ≤ V := by unfold V vol; positivity
  have hD_le_top : D_chiC p₁ l₁ W R one hone ψ ≤ top_err * V := by
    by_cases hD0 : 0 ≤ D_chiC p₁ l₁ W R one hone ψ
    · nlinarith only [hD_ub, hD0, hδ']
    · have htop_nn : 0 ≤ top_err := by
        dsimp only [top_err, loss_coef]
        have := C_kin_ref_pos
        have := partLossConst_pos
        have := step1ExConst2D_pos
        have := Sec1.rhoStarConst_pos .d2
        have hmx : 0 ≤ max 0 (R ^ 2 * μ) := le_max_left _ _
        positivity
      nlinarith only [hD0, htop_nn, hV_nn]
  have hkin_r := mul_le_mul_of_nonneg_left hkin hδ_rem0
  have hocc_352 := mul_le_mul_of_nonneg_left (hocc_S3.trans hocc) (show (0 : ℝ) ≤ 352 / s₁ ^ 2 by positivity)
  have hCn_term : (C_n * δ_rem) * occupation .d2 Finset.univ ψ ≤
      (C_n * δ_rem) * (rhoStarConst .d2 * V) :=
    mul_le_mul_of_nonneg_left hocc (mul_nonneg hCn hδ_rem0)
  linarith only [hstep4, hD_le_top, hkin_r, hocc_352, hCn_term]


end GlobalNuBounds
end SquareTJ.PlanarZ
