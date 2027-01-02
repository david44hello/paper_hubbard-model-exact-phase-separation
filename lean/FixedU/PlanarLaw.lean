-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Complex version of the two-size law from SquareTJ.NoReadLaw2D.
module

public import FixedU.PlanarExcess
import all SquareTJ.NoReadLaw2D
public import WeakExchange.WeightedMoments
public import WeakExchange.JointReadLabels
public import WeakExchange.OutsideSurface
public import WeakExchange.LabelLocal
public import WeakExchange.CrudeSigma
import all HubbardDoping.Spin.OneCell
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ
open SquareTJ.NoReadLaw2D

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.NoRead SquareTJ.NoReadOutside2D SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

section PartDrawLabels
variable {L p l : ℕ} [NeZero L] [NeZero p]
lemma betaNoRead2DC_nonneg {R w : ℝ} (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (Z : Region .d2 L) (f : CWave .d2 L) (Q : Sites .d2 L) :
    0 ≤ betaNoRead2DC p l q K τ η Z f Q := by
  unfold betaNoRead2DC partSingleMean2DC Law.mean
  refine Finset.sum_nonneg fun P _ =>
    mul_nonneg ((uniformLaw (PartDraw .d2 L p l)).nonnegative P) ?_
  refine integral_nonneg fun ω => mul_nonneg (partSpinLabelWeight_nonneg P f ω) ?_
  unfold Outside.untruncBadCharge
  refine Finset.sum_nonneg fun a _ => ?_
  split_ifs
  · have htr : 0 ≤ (partRawPair P f ω).localTrace (K.large a) :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
        (Complex.nonneg_iff.mp ((partRawPair P f ω).positive.diag_nonneg (i := (x, i)))).1
    linarith
  · exact le_rfl

theorem partRawPair_fits_kind {q M : ℕ} (D : Grid .d2 L q) {J b : ℝ} (hJ : 0 < J)
    {u : Sites .d2 L → Kind} {f : CWave .d2 L} (hf : D.complexAllowed J b M u f)
    {a : Sites .d2 L} (ha : a ∈ corners .d2 L q)
    (P : PartDraw .d2 L p l) {ω : CellIndex .d2 p → Label (Sites .d2 L)}
    (hp : 0 < partSpinLabelWeight P f ω) :
    Absorb.RawFitsKind D (polaronR .d2 (4 / J)) b (u a)
      (partRawPair P f ω) a := by
  let m := rhoStarConst .d2 * width .d2 J q ^ Dim.d2.toNat
  have hm : 0 < m := Outside.cube_mass_pos D (polaronR_pos .d2 (by positivity))
  let φ := f
  let t := Absorb.weightedTrace (partRawPair P φ ω) (fun x => D.χ a x ^ 2)
  have hbds (lo hi : ℝ) (hh : ∀ ξ, φ ξ ≠ 0 →
      lo ≤ blockCount (D.χ a) (holes ξ) ∧ blockCount (D.χ a) (holes ξ) ≤ hi) :
      lo ≤ t ∧ t ≤ hi := partRawPair_blockCount_bounds P hh hp
  have hu (X : Finset (Sites .d2 L)) : blockCount (D.χ a) X ≤ (q : ℝ) ^ Dim.d2.toNat := by
    rw [← D.mass a ha]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun _ _ _ => sq_nonneg _)
  have hfit (ξ) (h : φ ξ ≠ 0) := hf.1 ξ h a ha
  cases h : u a <;> simp only [h, Grid.fits, Grid.occ] at hfit
  · trivial
  · change 1 - b ≤ t / m ∧ t / m ≤ 2 + b
    rw [le_div_iff₀ hm, div_le_iff₀ hm]
    exact hbds _ _ fun ξ hξ => ⟨(le_div_iff₀ hm).mp (hfit ξ hξ).1,
      (div_le_iff₀ hm).mp (hfit ξ hξ).2⟩
  · change b / 8 ≤ t / m ∧ t / m ≤ 1 - 3 * b / 4
    rw [le_div_iff₀ hm, div_le_iff₀ hm]
    exact hbds _ _ fun ξ hξ => ⟨(le_div_iff₀ hm).mp (hfit ξ hξ).1,
      (div_le_iff₀ hm).mp (hfit ξ hξ).2⟩
  · change 2 + 3 * b / 4 ≤ t / m
    rw [le_div_iff₀ hm]
    exact (hbds _ ((q : ℝ) ^ Dim.d2.toNat) fun ξ hξ =>
      ⟨(le_div_iff₀ hm).mp (hfit ξ hξ), hu _⟩).1
  · change t / m ≤ b / 4 ∧ 1 / 32 ≤ t
    rw [div_le_iff₀ hm, and_comm]
    exact hbds _ _ fun ξ hξ => ⟨(hfit ξ hξ).2, (div_le_iff₀ hm).mp (hfit ξ hξ).1⟩
  · change t / m ≤ b / 4 ∧ t ≤ 1 / 16
    rw [div_le_iff₀ hm, ← le_min_iff]
    exact (hbds 0 _ fun ξ hξ => ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
      le_min ((div_le_iff₀ hm).mp (hfit ξ hξ).1) (hfit ξ hξ).2⟩).2

lemma partSingleMean2D_cubeOcc {q : ℕ} (D : Grid .d2 L q) (J : ℝ)
    {a : Sites .d2 L} (_ha : a ∈ corners .d2 L q) (f : CWave .d2 L) :
    partSingleMean2DC p l f (fun P ω =>
      Absorb.cubeOcc (partRawPair P f ω) D (polaronR .d2 (4 / J)) a) =
      ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) := by
  unfold partSingleMean2DC
  have hP : ∀ P : PartDraw .d2 L p l,
      (∫ ω, partSpinLabelWeight P f ω *
        Absorb.cubeOcc (partRawPair P f ω) D (polaronR .d2 (4 / J)) a
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) := by
    intro P
    let c := (rhoStarConst .d2 * width .d2 J q ^ Dim.d2.toNat)⁻¹
    have hpt : ∀ ω,
        partSpinLabelWeight P f ω *
          Absorb.cubeOcc (partRawPair P f ω) D (polaronR .d2 (4 / J)) a =
        c * ∑ X : Finset (Sites .d2 L), blockCount (D.χ a) X *
          ‖partLabelAmp P f ω X‖ ^ 2 := by
      intro ω
      unfold Absorb.cubeOcc Absorb.weightedTrace
      rw [div_eq_inv_mul, ← mul_assoc, mul_comm (partSpinLabelWeight P f ω) _,
        mul_assoc, partSpinLabelWeight_mul_partRawPair_trace]
      rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
      (integral_partLabelAmp_holes_expect P f (blockCount (D.χ a))).2,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold Grid.occ c
    rw [div_eq_mul_inv]
    ring
  have hmean_eq : (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
      ∫ ω, partSpinLabelWeight P f ω *
        Absorb.cubeOcc (partRawPair P f ω) D (polaronR .d2 (4 / J)) a
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      (uniformLaw (PartDraw .d2 L p l)).mean (fun _ =>
        ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ)) := by
    congr 1; funext P; exact hP P
  exact hmean_eq.trans ((uniformLaw (PartDraw .d2 L p l)).mean_const _)

lemma integrable_part_cube_branch {R w : ℝ} {q : ℕ} (D : Grid .d2 L q) (K : Cells .d2 L R w)
    (hR : 0 < R) (τ η : ℝ) (Z : Region .d2 L) (f : CWave .d2 L) (a : Sites .d2 L)
    (P : PartDraw .d2 L p l) :
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    let φ := f
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      Absorb.cubeOcc (partRawPair P φ ω) D R a) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      (partRawPair P φ ω).localTrace (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Z ω) (partRawPair P φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      K.badCharge η (partTruncPair P (partNoReadRegion τ P Z ω) φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Z ω) (partRawPair P φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      K.emptyVolume η (partTruncPair P (partNoReadRegion τ P Z ω) φ ω)
        (enlarged .d2 L q a)) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω *
      min (K.badCharge η (partTruncPair P (partNoReadRegion τ P Z ω) φ ω) (enlarged .d2 L q a))
        (((q : ℝ) / R) ^ 2)) m := by
  intro m φ
  let Y := enlarged .d2 L q a
  have htr_raw_int : ∀ A : Region .d2 L,
      Integrable (fun ω => partSpinLabelWeight P φ ω * (partRawPair P φ ω).localTrace A) m := by
    intro A
    have hpt : ∀ ω, partSpinLabelWeight P φ ω * (partRawPair P φ ω).localTrace A =
        ∑ X : Finset (Sites .d2 L), ((X ∩ A).card : ℝ) * ‖partLabelAmp P φ ω X‖ ^ 2 := by
      intro ω
      have h1 : (partRawPair P φ ω).localTrace A =
          ∑ x : Sites .d2 L, (if x ∈ A then (1 : ℝ) else 0) *
            ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re := by
        unfold Pair.localTrace
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, partSpinLabelWeight_mul_partRawPair_trace]
      refine Finset.sum_congr rfl fun X _ => ?_
      congr 1; simp only [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (integral_partLabelAmp_holes_expect P φ (fun X => ((X ∩ A).card : ℝ))).1.congr
      (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpt : ∀ ω, partSpinLabelWeight P φ ω * Absorb.cubeOcc (partRawPair P φ ω) D R a =
        (rhoStarConst .d2 * ((q : ℝ) / R) ^ Dim.d2.toNat)⁻¹ *
          ∑ X : Finset (Sites .d2 L), blockCount (D.χ a) X * ‖partLabelAmp P φ ω X‖ ^ 2 := by
      intro ω
      unfold Absorb.cubeOcc Absorb.weightedTrace
      rw [div_eq_inv_mul, ← mul_assoc, mul_comm (partSpinLabelWeight P φ ω) _, mul_assoc,
        partSpinLabelWeight_mul_partRawPair_trace]
      rfl
    exact ((integral_partLabelAmp_holes_expect P φ (blockCount (D.χ a))).1.const_mul _).congr
      (Filter.Eventually.of_forall fun ω => (hpt ω).symm)
  · exact integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        (partRawPair P φ ω).localTrace (Outside.lossRegion .d2 L q R w a \ Ω₀))
      fun Ω₀ => htr_raw_int _
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).1
      (M := ∑ c ∈ K.inside Y, (1 + ((K.large c).card : ℝ))) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ Outside.untruncBadCharge K (2 * η) Ω₀ (partRawPair P φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact add_nonneg zero_le_one (pair_localTrace_nonneg_le_2d _ _).1
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · linarith [(pair_localTrace_nonneg_le_2d (partRawPair P φ ω) (K.large c)).2]
      · positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        K.badCharge η (partTruncPair P Ω₀ φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.1
      (M := ∑ c ∈ K.inside Y, (1 + ((K.large c).card : ℝ))) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ K.badCharge η (partTruncPair P Ω₀ φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact add_nonneg zero_le_one (pair_localTrace_nonneg_le_2d _ _).1
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · linarith [(pair_localTrace_nonneg_le_2d (partTruncPair P Ω₀ φ ω) (K.large c)).2]
      · positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.2.1
      (M := ∑ c ∈ K.inside Y, vol .d2 R (K.box c)) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ Outside.untruncEmptyVolume K (2 * η) Ω₀ (partRawPair P φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · unfold vol; positivity
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · exact le_rfl
      · unfold vol; positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        K.emptyVolume η (partTruncPair P Ω₀ φ ω) Y) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      (measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.2.2
      (M := ∑ c ∈ K.inside Y, vol .d2 R (K.box c)) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ K.emptyVolume η (partTruncPair P Ω₀ φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · unfold vol; positivity
        · exact le_rfl
    rw [abs_of_nonneg hnn]
    exact Finset.sum_le_sum fun c _ => by
      split_ifs
      · exact le_rfl
      · unfold vol; positivity
  · refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω *
        min (K.badCharge η (partTruncPair P Ω₀ φ ω) Y) (((q : ℝ) / R) ^ 2)) fun Ω₀ => ?_
    refine integrable_part_weighted_bounded P φ
      ((measurable_part_badCharge_and_empty K η P Ω₀ Y φ).2.1.min measurable_const)
      (M := ((q : ℝ) / R) ^ 2) fun ω => ?_
    open Classical in
    have hnn : 0 ≤ K.badCharge η (partTruncPair P Ω₀ φ ω) Y :=
      Finset.sum_nonneg fun c _ => by
        split_ifs
        · exact add_nonneg zero_le_one (pair_localTrace_nonneg_le_2d _ _).1
        · exact le_rfl
    rw [abs_of_nonneg (le_min hnn (sq_nonneg _))]
    exact min_le_right _ _

lemma integrable_part_reductionCost (W : Window) (q : ℕ) (R μ δ τ : ℝ) (Z : Region .d2 L)
    (f : CWave .d2 L) (Y : Region .d2 L × Region .d2 L) (P : PartDraw .d2 L p l) :
    Integrable (fun ω => partSpinLabelWeight P f ω *
      reductionCost2D W q R μ δ
        (partTruncPair P (partNoReadRegion τ P Z ω) f ω) Y.1 Y.2)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  refine integrable_part_by_region τ P Z
    (fun Ω₀ ω => partSpinLabelWeight P f ω *
      reductionCost2D W q R μ δ (partTruncPair P Ω₀ f ω) Y.1 Y.2) fun Ω₀ => ?_
  obtain ⟨hq_i, hex_i⟩ := integrable_part_scalePair_truncPair P Ω₀ f
    (Absorb.psiHot q Y.1) (Absorb.psiHot_mem_Icc q Y.1) W R μ Y.2ᶜ
  refine ((hex_i.const_mul (1 - δ)).add (hq_i.const_mul (δ / 4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.add_apply, reductionCost2D]
  ring_nf
  congr 1

end PartDrawLabels

/-! ### Part 3: Localized Eq. `(7.4)` on `PartDraw .d2 L p l` (ZERO `1 / N_read` term!) -/

section PartDrawEq74

variable {L p l : ℕ} [NeZero L] [NeZero p]

theorem part_local_traceLoss_le {q M : ℕ} (D : Grid .d2 L q)
    {J b τ R : ℝ} {u : Sites .d2 L → Kind} {f : CWave .d2 L}
    (hf : D.complexAllowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (P : PartDraw .d2 L p l) (A : Region .d2 L) :
    let Z := Outside.nonVoidZone .d2 L q u
    (∫ ω, partSpinLabelWeight P f ω *
        (partRawPair P f ω).localTrace (A \ partNoReadRegion τ P Z ω)
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 *
        (R ^ 2 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) := by
  intro Z
  have hl : 1 ≤ l := hp.l_pos
  have h2l_pos : 1 ≤ 2 * l := by omega
  have h2lL : 2 * l ≤ L := by omega
  have h4l_lt : 4 * l < L := by omega
  have hL_crude : 24 * (Dim.d2.toNat * (2 * l)) + 2 * (2 * l) + 6 < L := by
    change 24 * (2 * (2 * l)) + 2 * (2 * l) + 6 < L; omega
  let φ := f
  let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  -- Express integrand as a finite sum over `(x ∈ A, X)`
  have htrace_eq : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
      partSpinLabelWeight P φ ω * (partRawPair P φ ω).localTrace (A \ partNoReadRegion τ P Z ω) =
      ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
    intro ω
    let wt : Sites .d2 L → ℝ := fun x => if x ∈ A \ partNoReadRegion τ P Z ω then 1 else 0
    have hloc : (partRawPair P φ ω).localTrace (A \ partNoReadRegion τ P Z ω) =
        ∑ x : Sites .d2 L, wt x * ∑ i : Fin 2, ((partRawPair P φ ω).Γ (x, i) (x, i)).re := by
      unfold Pair.localTrace; dsimp only [wt]
      simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hloc, partSpinLabelWeight_mul_partRawPair_trace P φ ω wt]
    calc
      ∑ X : Finset (Sites .d2 L), (∑ x ∈ X, wt x) * ‖partLabelAmp P φ ω X‖ ^ 2
        = ∑ X : Finset (Sites .d2 L), ∑ x ∈ A,
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun X _ => ?_
          rw [Finset.sum_mul]
          have hsub : (∑ x ∈ X, wt x * ‖partLabelAmp P φ ω X‖ ^ 2) =
              ∑ x ∈ A, if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
            have h1 : (∑ x ∈ X, wt x * ‖partLabelAmp P φ ω X‖ ^ 2) =
                ∑ x : Sites .d2 L, if x ∈ X ∧ x ∈ A ∧ x ∉ partNoReadRegion τ P Z ω then
                  ‖partLabelAmp P φ ω X‖ ^ 2 else 0 := by
              rw [← Finset.sum_subset (Finset.subset_univ X)]
              · refine Finset.sum_congr rfl fun x hx => ?_
                dsimp only [wt]
                by_cases hA : x ∈ A <;> by_cases hR' : x ∈ partNoReadRegion τ P Z ω <;>
                  simp [hx, hA, hR', Finset.mem_sdiff]
              · intro x _ hx; simp [hx]
            rw [h1, ← Finset.sum_subset (Finset.subset_univ A)]
            · refine Finset.sum_congr rfl fun x hx => by simp [hx]
            · intro x _ hx; simp [hx]
          exact hsub
      _ = _ := Finset.sum_comm
  -- Per `(x ∈ A, X)` integrability and high-flip bound
  have hper_xX : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)),
      Integrable (fun ω =>
        if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m ∧
      (∫ ω, (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      if x ∈ X then
        (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X)
      else 0 := by
    intro x X
    by_cases hxX : x ∈ X
    · by_cases hsubZ : partCell P (partCellOf P x) ⊆ Z
      · have hint_lhs : Integrable (fun ω =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) m := by
          refine integrable_part_by_region τ P Z
            (fun Ω₀ ω => if x ∈ X ∧ x ∉ Ω₀ then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) fun Ω₀ => ?_
          by_cases hcond : x ∈ X ∧ x ∉ Ω₀
          · simp only [ite_eq_left hcond]
            exact (integral_ampl (partCellOf P) X (holeVec φ X) (holeVec_dummy φ X)).1
          · simp only [ite_eq_right hcond]; exact integrable_zero _ _ _
        obtain ⟨hint_rhs, hle_rhs⟩ :=
          part_hi_flip_integral_le hp h2lL P X (holeVec φ X) (holeVec_dummy φ X) (partCellOf P x) hτ
        refine ⟨hint_lhs, ?_⟩
        have hpt_le : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
            (if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ≤
            (if τ * ((partCell P (partCellOf P x)).card : ℝ) < ((ω (partCellOf P x)).2.card : ℝ) then
              ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) := by
          intro ω
          by_cases hc : x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω
          · have hnot : ¬(((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                τ * ((partCell P (partCellOf P x)).card : ℝ) := by
              intro hle_c
              exact hc.2 ((mem_partNoReadRegion_iff hp h2lL).mpr ⟨hsubZ, hle_c⟩)
            have hcard_le : (((ω (partCellOf P x)).2 ∩ partCell P (partCellOf P x)).card : ℝ) ≤
                ((ω (partCellOf P x)).2.card : ℝ) := by
              exact_mod_cast Finset.card_le_card Finset.inter_subset_left
            have hlt : τ * ((partCell P (partCellOf P x)).card : ℝ) <
                ((ω (partCellOf P x)).2.card : ℝ) := lt_of_lt_of_le (not_le.mp hnot) hcard_le
            rw [ite_eq_left hc, ite_eq_left hlt]; rfl
          · rw [ite_eq_right hc]
            split_ifs
            · exact sq_nonneg _
            · exact le_rfl
        rw [ite_eq_left hxX]
        refine (integral_mono hint_lhs hint_rhs hpt_le).trans (hle_rhs.trans ?_)
        have hcard : (l : ℝ) ^ 2 ≤ ((partCell P (partCellOf P x)).card : ℝ) := by
          exact_mod_cast partCell_card_ge hp h2lL P (partCellOf P x)
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
        have hsq : (l : ℝ) ^ 4 ≤ ((partCell P (partCellOf P x)).card : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hcard 2
          linarith [show ((l : ℝ) ^ 2) ^ 2 = (l : ℝ) ^ 4 by ring]
        have hinv : 1 / (τ ^ 2 * ((partCell P (partCellOf P x)).card : ℝ) ^ 2) ≤
            1 / (τ ^ 2 * (l : ℝ) ^ 4) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq (sq_nonneg τ))
        have hsum_nn : 0 ≤ ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
        exact mul_le_mul_of_nonneg_right hinv hsum_nn
      · -- `¬ partCell P (partCellOf P x) ⊆ Z` implies `partLabelAmp P φ ω X = 0` since `x ∈ X` and `D.complexAllowed`
        have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
            if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) =
            fun _ => 0 := by
          funext ω
          have hamp0 : partLabelAmp P φ ω X = 0 := by
            have hmk : ∀ η : TJConf (Sites .d2 L), holes η = X → φ η = 0 := fun η hη => by
              by_contra hne
              have hfne : f η ≠ 0 := hne
              have hx_holes : x ∈ holes η := hη.symm ▸ hxX
              exact hsubZ (partCell_hole_subset_nonVoidZone D (hf.1 η hfne) hp h2l P hx_holes)
            unfold partLabelAmp ampl
            refine Finset.sum_eq_zero fun σ _ => ?_
            rw [holeVec_eq]
            split_ifs with h
            · rw [hmk _ (by convert holes_mkConf X σ), mul_zero]
            · rw [mul_zero]
          simp [hamp0]
        rw [hzero]
        refine ⟨integrable_zero _ _ _, ?_⟩
        rw [integral_zero, ite_eq_left hxX]
        exact mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num))
    · have hzero : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) =
          fun _ => 0 := by
        funext ω; rw [ite_eq_right (fun h => hxX h.1)]
      rw [hzero, ite_eq_right hxX]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
  -- Integrate term by term
  rw [integral_congr_ae (Filter.Eventually.of_forall htrace_eq)]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun X _ => (hper_xX x X).1]
  have hsum_int :
      (∑ x ∈ A,
        ∫ ω, (∑ X : Finset (Sites .d2 L),
          if x ∈ X ∧ x ∉ partNoReadRegion τ P Z ω then ‖partLabelAmp P φ ω X‖ ^ 2 else 0) ∂m) ≤
      (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [integral_finsetSum _ fun X _ => (hper_xX x X).1, Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => ?_
    have h1 := (hper_xX x X).2
    by_cases hxX : x ∈ X
    · simp only [hxX, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [hxX, ↓reduceIte, mul_zero] at h1 ⊢; exact h1
  -- Embed `(p', q')` pairs in `cellSites` into offsets `(u, u') ∈ [-2l, 2l]²`
  let box : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(2 * l : ℤ)) (2 * l : ℤ)
  have hbox_mem : ∀ u : Fin 2 → ℤ, u ∈ box ↔ ∀ j : Fin 2, |u j| ≤ (2 * l : ℤ) := by
    intro u; simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  let pairs : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    (box ×ˢ box).filter fun r => r.1 ≠ 0 ∧ r.2 ≠ 0 ∧ r.1 ≠ r.2
  have hpairs_card : (pairs.card : ℝ) ≤ 625 * (l : ℝ) ^ 4 := by
    have h1 : pairs.card ≤ (box ×ˢ box).card := Finset.card_filter_le _ _
    have hbox_card : box.card = (4 * l + 1) ^ 2 := by
      dsimp only [box]
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; omega
    have h2 : pairs.card ≤ (4 * l + 1) ^ 4 := by
      calc pairs.card ≤ box.card * box.card := by simpa [Finset.card_product] using h1
        _ = ((4 * l + 1) ^ 2) * ((4 * l + 1) ^ 2) := by rw [hbox_card]
        _ = (4 * l + 1) ^ 4 := by ring
    have h3 : (4 * l + 1 : ℝ) ≤ 5 * (l : ℝ) := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    have h4 : (pairs.card : ℝ) ≤ ((4 * l + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h2
    have h5 : ((4 * l + 1 : ℕ) : ℝ) ^ 4 ≤ (5 * (l : ℝ)) ^ 4 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) h3 4
    linarith [show (5 * (l : ℝ)) ^ 4 = 625 * (l : ℝ) ^ 4 by ring]
  let shift2 : (Fin 2 → ℤ) → Sites .d2 L := Plaquette.toTorus
  have hshift0 : shift2 0 = 0 := funext fun j => by
    change ((0 : ℤ) : ZMod L) = 0; simp
  have hcell_to_pairs : ∀ (x : Sites .d2 L) (X : Finset (Sites .d2 L)), x ∈ X →
      (∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
        ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
          pairE p' q' (holeVec φ X)) ≤
      ∑ uu ∈ pairs,
        let p' : Sites .d2 L := x + shift2 uu.1
        let q' : Sites .d2 L := x + shift2 uu.2
        if p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
    intro x X hxX
    set S := cellSites (partCellOf P) X (partCellOf P x)
    let f_pq : Sites .d2 L × Sites .d2 L → ℝ := fun pq =>
      if pq.1 ∉ X ∧ pq.2 ∉ X then pairE pq.1 pq.2 (holeVec φ X) else 0
    have hf_nn : ∀ pq, 0 ≤ f_pq pq := fun pq => by
      dsimp only [f_pq]; split_ifs
      · exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (by norm_num)
      · exact le_rfl
    let phi : (Fin 2 → ℤ) × (Fin 2 → ℤ) → Sites .d2 L × Sites .d2 L := fun uu =>
      (x + shift2 uu.1, x + shift2 uu.2)
    have hinj : Set.InjOn phi (pairs : Set ((Fin 2 → ℤ) × (Fin 2 → ℤ))) := by
      intro uu₁ huu₁ uu₂ huu₂ heq
      have h1 : uu₁.1 ∈ box ∧ uu₁.2 ∈ box := Finset.mem_product.mp (Finset.mem_filter.mp huu₁).1
      have h2 : uu₂.1 ∈ box ∧ uu₂.2 ∈ box := Finset.mem_product.mp (Finset.mem_filter.mp huu₂).1
      have hfst : shift2 uu₁.1 = shift2 uu₂.1 := add_left_cancel (congrArg Prod.fst heq)
      have hsnd : shift2 uu₁.2 = shift2 uu₂.2 := add_left_cancel (congrArg Prod.snd heq)
      have hcoord_eq : ∀ (u w : Fin 2 → ℤ), u ∈ box → w ∈ box →
          shift2 u = shift2 w → u = w := by
        intro u w hu hw hzw
        funext j
        have huj := abs_le.mp ((hbox_mem u).mp hu j)
        have hwj := abs_le.mp ((hbox_mem w).mp hw j)
        have hz : ((u j - w j : ℤ) : ZMod L) = 0 := by
          push_cast; exact sub_eq_zero.mpr (congrFun hzw j)
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        have hlt : -(L : ℤ) < u j - w j ∧ u j - w j < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      exact Prod.ext (hcoord_eq _ _ h1.1 h2.1 hfst) (hcoord_eq _ _ h1.2 h2.2 hsnd)
    have hsub : (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')) ⊆ pairs.image phi := by
      intro pq hpq
      rcases Finset.mem_biUnion.mp hpq with ⟨p', hpS, hpq'⟩
      rcases Finset.mem_image.mp hpq' with ⟨q', hqS, rfl⟩
      have hx_fc : x ∈ partCell P (partCellOf P x) := mem_partCell_partCellOf hp h2lL P x
      have hp_fc : p' ∈ partCell P (partCellOf P x) := cellSites_partCellOf_subset hp h2lL P X _ hpS
      have hq_fc : q' ∈ partCell P (partCellOf P x) :=
        cellSites_partCellOf_subset hp h2lL P X _ (Finset.mem_of_mem_erase hqS)
      have hp_nX : p' ∉ X := (Finset.mem_filter.mp hpS).2.2
      have hq_nX : q' ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqS)).2.2
      have hne_pq : p' ≠ q' := (Finset.ne_of_mem_erase hqS).symm
      have hne_px : p' ≠ x := fun h => hp_nX (h ▸ hxX)
      have hne_qx : q' ≠ x := fun h => hq_nX (h ▸ hxX)
      obtain ⟨u, hu_bd, hu_eq⟩ := partCell_offset hp P (partCellOf P x) hx_fc hp_fc
      obtain ⟨u', hu'_bd, hu'_eq⟩ := partCell_offset hp P (partCellOf P x) hx_fc hq_fc
      have hp_eq : x + shift2 u = p' := hu_eq.symm
      have hq_eq : x + shift2 u' = q' := hu'_eq.symm
      refine Finset.mem_image.mpr ⟨(u, u'), ?_, Prod.ext hp_eq hq_eq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(hbox_mem u).mpr hu_bd, (hbox_mem u').mpr hu'_bd⟩,
        ?_, ?_, ?_⟩
      · intro h0; dsimp only at h0; apply hne_px
        rw [← hp_eq, h0, hshift0, add_zero]
      · intro h0; dsimp only at h0; apply hne_qx
        rw [← hq_eq, h0, hshift0, add_zero]
      · intro heq; dsimp only at heq; apply hne_pq; rw [← hp_eq, ← hq_eq, heq]
    have hlhs_eq :
        (∑ p' ∈ S, ∑ q' ∈ S.erase p', pairE p' q' (holeVec φ X)) =
        ∑ pq ∈ (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')), f_pq pq := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun p' hpS => ?_
        rw [Finset.sum_image (fun q₁ _ q₂ _ h => congrArg Prod.snd h)]
        refine Finset.sum_congr rfl fun q' hqS => ?_
        have hp_nX : p' ∉ X := (Finset.mem_filter.mp hpS).2.2
        have hq_nX : q' ∉ X := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hqS)).2.2
        simp [f_pq, hp_nX, hq_nX]
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro pq h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (congrArg Prod.fst h).symm
    change (∑ p' ∈ S, ∑ q' ∈ S.erase p', pairE p' q' (holeVec φ X)) ≤ _
    rw [hlhs_eq]
    calc
      ∑ pq ∈ (S.biUnion fun p' => (S.erase p').image fun q' => (p', q')), f_pq pq
        ≤ ∑ pq ∈ pairs.image phi, f_pq pq :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun pq _ _ => hf_nn pq
      _ = ∑ uu ∈ pairs, f_pq (phi uu) := Finset.sum_image (fun a ha b hb h => hinj ha hb h)
  -- Sum over `x ∈ A` and apply `Crude.weighted_sum_readings_singletIn_offsets_le`
  have hsum_all :
      (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
        if x ∈ X then
          ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
            ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
              pairE p' q' (holeVec φ X)
        else 0) ≤
      partLossConst * (l : ℝ) ^ 6 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := by
    have hstep1 :
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0) ≤
        ∑ uu ∈ pairs, ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
      calc
        _ ≤ ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
              ∑ uu ∈ pairs,
                let p' : Sites .d2 L := x + shift2 uu.1
                let q' : Sites .d2 L := x + shift2 uu.2
                if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun X _ => ?_
            by_cases hxX : x ∈ X
            · simp only [hxX, true_and, ↓reduceIte]
              exact hcell_to_pairs x X hxX
            · simp [hxX]
        _ = ∑ x ∈ A, ∑ uu ∈ pairs, ∑ X : Finset (Sites .d2 L),
              let p' : Sites .d2 L := x + shift2 uu.1
              let q' : Sites .d2 L := x + shift2 uu.2
              if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    have hper_uu : ∀ uu ∈ pairs,
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) ≤
        Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
          kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := by
      intro uu huu
      obtain ⟨hmem_prod, hu1, hu2, hne⟩ := Finset.mem_filter.mp huu
      obtain ⟨hu1b, hu2b⟩ := Finset.mem_product.mp hmem_prod
      have hu1_bd := (hbox_mem uu.1).mp hu1b
      have hu2_bd := (hbox_mem uu.2).mp hu2b
      have hne_zmod : ∀ (w₁ w₂ : Fin 2 → ℤ), (∀ j, |w₁ j| ≤ (2 * l : ℤ)) →
          (∀ j, |w₂ j| ≤ (2 * l : ℤ)) → w₁ ≠ w₂ → shift2 w₁ ≠ shift2 w₂ := by
        intro w₁ w₂ hw₁ hw₂ hneq heq
        apply hneq; funext j
        have h1 := abs_le.mp (hw₁ j)
        have h2 := abs_le.mp (hw₂ j)
        have hz : ((w₁ j - w₂ j : ℤ) : ZMod L) = 0 := by
          push_cast; exact sub_eq_zero.mpr (congrFun heq j)
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
        have hlt : -(L : ℤ) < w₁ j - w₂ j ∧ w₁ j - w₂ j < (L : ℤ) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      have hz0 : ∀ j : Fin 2, |(0 : Fin 2 → ℤ) j| ≤ (2 * l : ℤ) := fun _ => by simp
      have h1_ne : shift2 uu.1 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.1 0 hu1_bd hz0 hu1
      have h2_ne : shift2 uu.2 ≠ 0 := by rw [← hshift0]; exact hne_zmod uu.2 0 hu2_bd hz0 hu2
      have h12_ne : shift2 uu.1 ≠ shift2 uu.2 := hne_zmod uu.1 uu.2 hu1_bd hu2_bd hne
      have hsing_eq : ∀ x : Sites .d2 L,
          (∑ X : Finset (Sites .d2 L),
            let p' : Sites .d2 L := x + shift2 uu.1
            let q' : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) =
          singletIn (x + shift2 uu.1) (x + shift2 uu.2) (fun η => η x = none) f := by
        intro x
        set p' : Sites .d2 L := x + shift2 uu.1
        set q' : Sites .d2 L := x + shift2 uu.2
        have hpq : p' ≠ q' := fun h => h12_ne (funext fun j => by
          have hc := congrFun h j; dsimp only [p', q', Pi.add_apply] at hc; exact add_left_cancel hc)
        have hxp : x ≠ p' := fun h => h1_ne (funext fun j => by
          have hc : x j + shift2 uu.1 j = x j + 0 := by
            have := (congrFun h j).symm; dsimp only [p', Pi.add_apply] at this; simpa using this
          exact add_left_cancel hc)
        have hxq : x ≠ q' := fun h => h2_ne (funext fun j => by
          have hc : x j + shift2 uu.2 j = x j + 0 := by
            have := (congrFun h j).symm; dsimp only [q', Pi.add_apply] at this; simpa using this
          exact add_left_cancel hc)
        rw [← singletIn_eq (stdSign (Sites .d2 L)) φ x p' q' hpq hxp hxq]
        let gX : Finset (Sites .d2 L) → ℝ := fun X =>
          if p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0
        have hlhs : (∑ X : Finset (Sites .d2 L),
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0) =
            ∑ X ∈ Finset.univ.filter (fun X : Finset (Sites .d2 L) => x ∈ X), gX X := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun X _ => ?_
          dsimp only [gX]
          by_cases h1 : x ∈ X <;> by_cases h2 : p' ∉ X ∧ q' ∉ X <;> simp [h1, h2]
        have hrhs : (∑ Y : Finset (Sites .d2 L),
            if p' ∉ insert x Y ∧ q' ∉ insert x Y then
              pairE p' q' (amp (stdSign (Sites .d2 L)).sgn (holeVec φ) Y x) else 0) =
            ∑ Y ∈ Finset.univ.filter (fun Y : Finset (Sites .d2 L) => x ∉ Y), gX (insert x Y) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [pairE_amp]
          dsimp only [gX]
          by_cases hxY : x ∈ Y <;> by_cases h2 : p' ∉ insert x Y ∧ q' ∉ insert x Y <;>
            simp [hxY, h2]
        rw [hlhs, hrhs]
        symm
        refine Finset.sum_bij (fun Y _ => insert x Y) ?_ ?_ ?_ ?_
        · intro Y _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x Y⟩
        · intro Y₁ hY₁ Y₂ hY₂ heq
          have h1 : x ∉ Y₁ := (Finset.mem_filter.mp hY₁).2
          have h2 : x ∉ Y₂ := (Finset.mem_filter.mp hY₂).2
          have := congrArg (fun T => T.erase x) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · intro X hX
          have hxX : x ∈ X := (Finset.mem_filter.mp hX).2
          exact ⟨X.erase x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase x X⟩,
            Finset.insert_erase hxX⟩
        · intro _ _; rfl
      have hcrude := Crude.weighted_sum_readings_singletIn_offsets_le
        (d := .d2) (L := L) (Rd := Unit) (b := 2 * l) h2l_pos hL_crude
        (Z₀ := A) (wt := fun _ => 1) (M := 1) (A_kin := 1) (B_occ := 0)
        zero_le_one zero_le_one le_rfl (fun _ _ => ⟨zero_le_one, le_rfl⟩)
        (fS := fun _ => f) (f₀ := f)
        (fun u v _ => by simp) uu.1 uu.2
        (fun j => by exact_mod_cast hu1_bd j) (fun j => by exact_mod_cast hu2_bd j)
      have hRw : ((24 * Dim.d2.toNat + 4) * (2 * l) : ℕ) = 104 * l := by
        change (24 * 2 + 4) * (2 * l) = 104 * l; ring
      simp only [hRw, one_mul, zero_mul, add_zero, Finset.univ_unique, Finset.sum_singleton] at hcrude
      calc
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
            let p' : Sites .d2 L := x + shift2 uu.1
            let q' : Sites .d2 L := x + shift2 uu.2
            if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
          = ∑ x ∈ A, singletIn (x + shift2 uu.1) (x + shift2 uu.2) (fun η => η x = none) f :=
            Finset.sum_congr rfl fun x _ => hsing_eq x
        _ ≤ Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
              kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := hcrude
    refine hstep1.trans ?_
    have hk_nn := Crude.kinetic_nonneg .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f
    have hlc_pos := Loops.loopConst_pos 2
    calc
      (∑ uu ∈ pairs, ∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          let p' : Sites .d2 L := x + shift2 uu.1
          let q' : Sites .d2 L := x + shift2 uu.2
          if x ∈ X ∧ p' ∉ X ∧ q' ∉ X then pairE p' q' (holeVec φ X) else 0)
        ≤ ∑ _uu ∈ pairs, (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
            kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) :=
          Finset.sum_le_sum hper_uu
      _ = (pairs.card : ℝ) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
            kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (625 * (l : ℝ) ^ 4) * (Loops.loopConst 2 * ((2 * l : ℕ) : ℝ) ^ 2 *
            kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) :=
          mul_le_mul_of_nonneg_right hpairs_card (by positivity)
      _ = partLossConst * (l : ℝ) ^ 6 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f := by
          unfold partLossConst; push_cast; ring
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  refine hsum_int.trans ?_
  calc
    (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
        (∑ x ∈ A, ∑ X : Finset (Sites .d2 L),
          if x ∈ X then
            ∑ p' ∈ cellSites (partCellOf P) X (partCellOf P x),
              ∑ q' ∈ (cellSites (partCellOf P) X (partCellOf P x)).erase p',
                pairE p' q' (holeVec φ X)
          else 0)
      ≤ (1 / (τ ^ 2 * (l : ℝ) ^ 4)) *
          (partLossConst * (l : ℝ) ^ 6 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) :=
        mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 *
          (R ^ 2 * kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) A) f) := by
        field_simp [hτ.ne', hl0.ne', hR.ne']

theorem partSingleMean2D_traceLoss_le {q M : ℕ} (D : Grid .d2 L q)
    {J b w τ R : ℝ} {u : Sites .d2 L → Kind} {f : CWave .d2 L}
    (hf : D.complexAllowed J b M u f) (hp : CellParams L p l)
    (h2l : 2 * l ≤ q) (hL_big : 100 * l + 6 < L) (hτ : 0 < τ) (hR : 0 < R)
    (hscale : 21 * w * R + ((104 * l : ℕ) : ℝ) ≤ q)
    {a : Sites .d2 L} (ha : a ∈ corners .d2 L q) :
    let Z := Outside.nonVoidZone .d2 L q u
    partSingleMean2DC p l f (fun P ω =>
      (partRawPair P f ω).localTrace
        (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) ≤
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.fiveEnergy .d2 R q f a := by
  intro Z
  have hfive : thicken .d2 ((104 * l : ℕ) : ℝ) (Outside.lossRegion .d2 L q R w a) ⊆
      Absorb.fiveCube .d2 L q a :=
    (Crude.thicken_thicken_subset _).trans
      (Outside.thicken_subset_five D ha (by linarith))
  unfold partSingleMean2DC
  refine le_trans (b := (uniformLaw (PartDraw .d2 L p l)).mean fun _ =>
      (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.fiveEnergy .d2 R q f a)
    ?_ ((uniformLaw (PartDraw .d2 L p l)).mean_const _).le
  refine (uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ => ?_
  refine (part_local_traceLoss_le D hf hp h2l hL_big hτ hR P
    (Outside.lossRegion .d2 L q R w a)).trans ?_
  have hkin : kinetic .d2 (thicken .d2 ((104 * l : ℕ) : ℝ) (Outside.lossRegion .d2 L q R w a)) f ≤
      kinetic .d2 (Absorb.fiveCube .d2 L q a) f :=
    Crude.kinetic_mono hfive f
  have hpl := partLossConst_pos
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hkin (sq_nonneg R)) (by positivity)

end PartDrawEq74

/-! ### Part 4: Two-size 50/50 Carathéodory sample extraction (`finite_twoSize_law`) -/

section TwoSizeSample

variable {L p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁]

private def decodeOutcome :
    (PartDraw .d2 L p l × (CellIndex .d2 p → Label (Sites .d2 L))) ⊕
      (PartDraw .d2 L p₁ l₁ × (CellIndex .d2 p₁ → Label (Sites .d2 L))) →
      TwoSizeOutcome L p p₁ l l₁
  | .inl (P, ω) => .small P ω
  | .inr (P₁, ω₁) => .large P₁ ω₁

/-- Finite Carathéodory sample for the 50/50 two-size `PartDraw` no-reading experiment,
exact on any finite family `F` of observables that are integrable on both branches. -/
theorem finite_twoSize_law {ι : Type} [Fintype ι] {f : CWave .d2 L} (hf : nsq f = 1)
    (F : ι → NoReadObservable2D L p p₁ l l₁)
    (hsmall : ∀ j P, Integrable (fun ω =>
      partSpinLabelWeight P f ω * F j (.small P ω))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hlarge : ∀ j P₁, Integrable (fun ω₁ =>
      partSpinLabelWeight P₁ f ω₁ * F j (.large P₁ ω₁))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p₁))) :
    ∃ (n : ℕ) (ν : Law (Fin n)) (o : Fin n → TwoSizeOutcome L p p₁ l l₁),
      (∀ i, 0 < outcomeWeight f (o i)) ∧
      ∀ j, ν.mean (fun i => F j (o i)) = noReadLabelMean2DC p p₁ l l₁ f (F j) := by
  classical
  let A₁ := PartDraw .d2 L p l
  let B₁ := CellIndex .d2 p → Label (Sites .d2 L)
  let A₂ := PartDraw .d2 L p₁ l₁
  let B₂ := CellIndex .d2 p₁ → Label (Sites .d2 L)
  let _ : MeasurableSpace A₁ := ⊤
  let _ : MeasurableSpace A₂ := ⊤
  have : MeasurableSingletonClass A₁ := ⟨fun _ => trivial⟩
  have : MeasurableSingletonClass A₂ := ⟨fun _ => trivial⟩
  let ρ₁ := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  let ρ₂ := allMeasure (Sites .d2 L) (CellIndex .d2 p₁)
  have : IsFiniteMeasure ρ₁ := isFiniteMeasure_allMeasure_part L p
  have : IsFiniteMeasure ρ₂ := isFiniteMeasure_allMeasure_part L p₁
  let μ₁ : Measure (A₁ × B₁) := Measure.count.prod ρ₁
  let μ₂ : Measure (A₂ × B₂) := Measure.count.prod ρ₂
  let μ : Measure ((A₁ × B₁) ⊕ (A₂ × B₂)) := μ₁.map Sum.inl + μ₂.map Sum.inr
  let w₁ : A₁ × B₁ → ℝ := fun t =>
    (1 / 2 : ℝ) * (uniformLaw A₁).weight t.1 * partSpinLabelWeight t.1 f t.2
  let w₂ : A₂ × B₂ → ℝ := fun t =>
    (1 / 2 : ℝ) * (uniformLaw A₂).weight t.1 * partSpinLabelWeight t.1 f t.2
  let w : (A₁ × B₁) ⊕ (A₂ × B₂) → ℝ := Sum.elim w₁ w₂
  have hm₁ : Measurable w₁ := measurable_from_prod_countable_right fun P =>
    show Measurable fun ω => ((1 / 2 : ℝ) * (uniformLaw A₁).weight P) *
        partSpinLabelWeight P f ω from
      measurable_const.mul (measurable_partSpinLabelWeight P f)
  have hm₂ : Measurable w₂ := measurable_from_prod_countable_right fun P₁ =>
    show Measurable fun ω₁ => ((1 / 2 : ℝ) * (uniformLaw A₂).weight P₁) *
        partSpinLabelWeight P₁ f ω₁ from
      measurable_const.mul (measurable_partSpinLabelWeight P₁ f)
  have hm : Measurable w := Measurable.sumElim hm₁ hm₂
  have hn : ∀ z, 0 ≤ w z := by
    rintro (⟨P, ω⟩ | ⟨P₁, ω₁⟩)
    · exact mul_nonneg (mul_nonneg (by positivity) ((uniformLaw A₁).nonnegative P))
        (partSpinLabelWeight_nonneg P f ω)
    · exact mul_nonneg (mul_nonneg (by positivity) ((uniformLaw A₂).nonnegative P₁))
        (partSpinLabelWeight_nonneg P₁ f ω₁)
  have hinl : MeasurableEmbedding (Sum.inl : A₁ × B₁ → (A₁ × B₁) ⊕ (A₂ × B₂)) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.mpr hs⟩
  have hinr : MeasurableEmbedding (Sum.inr : A₂ × B₂ → (A₁ × B₁) ⊕ (A₂ × B₂)) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => measurableSet_inr_image.mpr hs⟩
  have hint_sum : ∀ (h : (A₁ × B₁) ⊕ (A₂ × B₂) → ℝ),
      Integrable (h ∘ Sum.inl) μ₁ → Integrable (h ∘ Sum.inr) μ₂ →
      Integrable h μ ∧ (∫ z, h z ∂μ) = (∫ t, h (.inl t) ∂μ₁) + (∫ t, h (.inr t) ∂μ₂) := by
    intro h h₁ h₂
    have hi₁ : Integrable h (μ₁.map Sum.inl) := hinl.integrable_map_iff.mpr h₁
    have hi₂ : Integrable h (μ₂.map Sum.inr) := hinr.integrable_map_iff.mpr h₂
    refine ⟨integrable_add_measure.mpr ⟨hi₁, hi₂⟩, ?_⟩
    rw [integral_add_measure hi₁ hi₂, hinl.integral_map, hinr.integral_map]
  have hw₁_int : Integrable w₁ μ₁ :=
    JointState.integrable_read_prod fun P =>
      show Integrable (fun ω => ((1 / 2 : ℝ) * (uniformLaw A₁).weight P) *
          partSpinLabelWeight P f ω) ρ₁ from
        ((integral_partSpinLabelWeight P f).1).const_mul _
  have hw₂_int : Integrable w₂ μ₂ :=
    JointState.integrable_read_prod fun P₁ =>
      show Integrable (fun ω₁ => ((1 / 2 : ℝ) * (uniformLaw A₂).weight P₁) *
          partSpinLabelWeight P₁ f ω₁) ρ₂ from
        ((integral_partSpinLabelWeight P₁ f).1).const_mul _
  obtain ⟨hw, hw_int_eq⟩ := hint_sum w hw₁_int hw₂_int
  have hmass : (∫ z, w z ∂μ) = 1 := by
    rw [hw_int_eq]
    have h1 : (∫ t, w₁ t ∂μ₁) = (1 / 2 : ℝ) * nsq f := by
      unfold μ₁
      rw [integral_prod _ hw₁_int, integral_count]
      have h1_each : ∀ P : A₁, (∫ ω, w₁ (P, ω) ∂ρ₁) =
          (1 / 2 : ℝ) * (uniformLaw A₁).weight P * nsq f := fun P => by
        dsimp only [w₁, ρ₁]
        rw [integral_const_mul, (integral_partSpinLabelWeight P f).2]
      rw [Finset.sum_congr rfl fun P _ => h1_each P]
      have hsum : ∑ P : A₁, (1 / 2 : ℝ) * (uniformLaw A₁).weight P * nsq f =
          (1 / 2 : ℝ) * (∑ P : A₁, (uniformLaw A₁).weight P) * nsq f := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum, (uniformLaw A₁).total, mul_one]
    have h2 : (∫ t, w₂ t ∂μ₂) = (1 / 2 : ℝ) * nsq f := by
      unfold μ₂
      rw [integral_prod _ hw₂_int, integral_count]
      have h2_each : ∀ P₁ : A₂, (∫ ω₁, w₂ (P₁, ω₁) ∂ρ₂) =
          (1 / 2 : ℝ) * (uniformLaw A₂).weight P₁ * nsq f := fun P₁ => by
        dsimp only [w₂, ρ₂]
        rw [integral_const_mul, (integral_partSpinLabelWeight P₁ f).2]
      rw [Finset.sum_congr rfl fun P₁ _ => h2_each P₁]
      have hsum : ∑ P₁ : A₂, (1 / 2 : ℝ) * (uniformLaw A₂).weight P₁ * nsq f =
          (1 / 2 : ℝ) * (∑ P₁ : A₂, (uniformLaw A₂).weight P₁) * nsq f := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum, (uniformLaw A₂).total, mul_one]
    change (∫ t, w₁ t ∂μ₁) + (∫ t, w₂ t ∂μ₂) = 1
    rw [h1, h2, hf]; ring
  let G : ι → (A₁ × B₁) ⊕ (A₂ × B₂) → ℝ := fun j z => F j (decodeOutcome z)
  have hG_branch : ∀ j,
      Integrable (fun t => w₁ t * F j (.small t.1 t.2)) μ₁ ∧
      Integrable (fun t => w₂ t * F j (.large t.1 t.2)) μ₂ := by
    intro j
    refine ⟨JointState.integrable_read_prod fun P => ?_,
      JointState.integrable_read_prod fun P₁ => ?_⟩
    · exact ((hsmall j P).const_mul ((1 / 2 : ℝ) * (uniformLaw A₁).weight P)).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only [w₁]; ring)
    · exact ((hlarge j P₁).const_mul ((1 / 2 : ℝ) * (uniformLaw A₂).weight P₁)).congr
        (Filter.Eventually.of_forall fun ω₁ => by dsimp only [w₂]; ring)
  have hG : ∀ j, Integrable (fun z => w z * G j z) μ := fun j =>
    (hint_sum (fun z => w z * G j z) (hG_branch j).1 (hG_branch j).2).1
  obtain ⟨n, ν, x, hx, he⟩ := Moments.weighted_law hm hn hw hmass G hG
  refine ⟨n, ν, fun i => decodeOutcome (x i), ?_, ?_⟩
  · intro i
    dsimp only
    have hxi := hx i
    cases hx_eq : x i with
    | inl t =>
      rw [hx_eq] at hxi
      dsimp only [w, Sum.elim, w₁, decodeOutcome, outcomeWeight] at hxi ⊢
      exact pos_of_mul_pos_right hxi (mul_nonneg (by norm_num) ((uniformLaw A₁).nonnegative t.1))
    | inr t =>
      rw [hx_eq] at hxi
      dsimp only [w, Sum.elim, w₂, decodeOutcome, outcomeWeight] at hxi ⊢
      exact pos_of_mul_pos_right hxi (mul_nonneg (by norm_num) ((uniformLaw A₂).nonnegative t.1))
  · intro j
    refine (he j).trans ?_
    rw [(hint_sum (fun z => w z * G j z) (hG_branch j).1 (hG_branch j).2).2]
    have h1 : (∫ t, w₁ t * F j (.small t.1 t.2) ∂μ₁) =
        (1 / 2 : ℝ) * partSingleMean2DC p l f (fun P ω => F j (.small P ω)) := by
      unfold μ₁
      rw [integral_prod _ (hG_branch j).1, integral_count]
      dsimp only [w₁, ρ₁]
      simp_rw [mul_assoc, integral_const_mul, ← Finset.mul_sum]
      rfl
    have h2 : (∫ t, w₂ t * F j (.large t.1 t.2) ∂μ₂) =
        (1 / 2 : ℝ) * partSingleMean2DC p₁ l₁ f (fun P₁ ω₁ => F j (.large P₁ ω₁)) := by
      unfold μ₂
      rw [integral_prod _ (hG_branch j).2, integral_count]
      dsimp only [w₂, ρ₂]
      simp_rw [mul_assoc, integral_const_mul, ← Finset.mul_sum]
      rfl
    change (∫ t, w₁ t * F j (.small t.1 t.2) ∂μ₁) +
        (∫ t, w₂ t * F j (.large t.1 t.2) ∂μ₂) = _
    rw [h1, h2]
    rfl

end TwoSizeSample

def SpinEstimate (c₀ : ℝ) : Prop :=
  ∀ (C₂ : ℝ), 1 ≤ C₂ →
  ∀ (b : ℝ), 0 < b → b < 1 / 8 →
  ∀ (w : ℝ), 1 ≤ w →
  ∀ (η : ℝ), 0 < η →
  ∀ (M : ℕ), 20 ≤ M →
  ∀ (S : ℝ), 1000 * w ≤ S →
  ∀ (τ δ δ_out δ_β : ℝ), 0 < τ → 0 < δ → δ ≤ 1 / 2 → 0 < δ_out → 0 < δ_β →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R;
    let l₁ := largeCellSide2D R c₀ w;
    ∀ {J : ℝ}, 0 < J → R = polaronR .d2 (4 / J) →
    ∀ (q : ℕ), 2 ≤ q → (q : ℝ) / R ∈ Set.Icc (1000 * w) S →
      NoReadGeometry2D R w q l l₁ →
    ∀ (W : Window) (μ : ℝ),
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ (D : Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ (u : Sites .d2 L → Kind) (g : CWave .d2 L),
      D.complexAllowed J b M u g → nsq g = 1 →
      ∃ X : NoReadSample2DC p p₁ l l₁ (Outside.nonVoidZone .d2 L q u) g,
        X.Cubes D K τ η ∧
        ExactCosts X W q R μ δ τ ∧
        Absorb.ComplexSpinLaw D (fun _ => K) J b η C₂ 2 δ_out δ_β M u g
          (betaNoRead2DC p l q K τ η (Outside.nonVoidZone .d2 L q u) g)
          X.ν X.raw (X.cut τ)

theorem noReadSpinLaw2D {c₀ : ℝ} (hc₀ : 0 < c₀) : SpinEstimate c₀ := by
  intro C₂ hC₂ b hb hb8 w hw η hη M hM S hS τ δ δ_out δ_β hτ hδ hδ_half hδ_out hδ_β
  have hw0 : 0 < w := by linarith
  have h2η : 0 < 2 * η := by positivity
  have hρ_pos : 0 < rhoStarConst .d2 := Sec1.rhoStarConst_pos .d2
  have hpl_pos : 0 < partLossConst := partLossConst_pos
  have hCbad1 : 1 ≤ Outside.cellBadConst .d2 w (2 * η) :=
    Outside.one_le_cellBadConst .d2 hw0.le h2η
  have hCbad_pos : 0 < Outside.cellBadConst .d2 w (2 * η) := by linarith
  have hS_pos : 0 < S := by linarith
  -- Target smallness thresholds for `l / R` and `l₁ / R`
  let ε₁ : ℝ := Real.sqrt (rhoStarConst .d2 * δ_out / ((partLossConst / τ ^ 2) * C₂))
  let ε₂ : ℝ := Real.sqrt (δ_β / (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
    ((partLossConst / τ ^ 2) * C₂ * S ^ 2)))
  let ε : ℝ := min (min ε₁ ε₂) 1
  have hε₁_pos : 0 < ε₁ := Real.sqrt_pos.mpr (by positivity)
  have hε₂_pos : 0 < ε₂ := Real.sqrt_pos.mpr (by positivity)
  have hε_pos : 0 < ε := lt_min (lt_min hε₁_pos hε₂_pos) zero_lt_one
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    smallCellSide2D_div_R_tendsto_zero.eventually (gt_mem_nhds hε_pos),
    (largeCellSide2D_div_R_tendsto_zero hc₀ hw0).eventually (gt_mem_nhds hε_pos)]
    with R hR1 hsmall_lt hlarge_lt
  intro l l₁ J hJ hRJ q hq2 hq_mem hgeo W μ
  have hR0 : 0 < R := by linarith
  have hwR1 : 1 ≤ w * R := by nlinarith
  have h1000 : 1000 * w ≤ (q : ℝ) / R := hq_mem.1
  have hqS : (q : ℝ) / R ≤ S := hq_mem.2
  have hq_ge : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hR0).mp h1000
  have hl_R : (l : ℝ) / R ≤ ε := hsmall_lt.le
  have hl₁_R : (l₁ : ℝ) / R ≤ ε := hlarge_lt.le
  have hl_le_R : (l : ℝ) ≤ R := by
    have := hl_R.trans (min_le_right _ _)
    exact (div_le_one hR0).mp this
  have hl₁_le_R : (l₁ : ℝ) ≤ R := by
    have := hl₁_R.trans (min_le_right _ _)
    exact (div_le_one hR0).mp this
  have hscale_l : 21 * w * R + ((104 * l : ℕ) : ℝ) ≤ q := by
    push_cast; nlinarith
  have hscale_l₁ : 21 * w * R + ((104 * l₁ : ℕ) : ℝ) ≤ q := by
    push_cast; nlinarith
  have h2lq : 2 * l ≤ q := by have := hgeo.fine_small; omega
  have h2l₁q : 2 * l₁ ≤ q := by have := hgeo.fine_large; omega
  filter_upwards [eventually_ge_atTop (max (100 * l + 7) (100 * l₁ + 7))] with L hL_ge
  intro _ _ D K _ _ p p₁ _ _ hp hp₁ u g hg hunit
  have hL_l : 100 * l + 6 < L := by have := (le_max_left _ _).trans hL_ge; omega
  have hL_l₁ : 100 * l₁ + 6 < L := by have := (le_max_right _ _).trans hL_ge; omega
  let Z := Outside.nonVoidZone .d2 L q u
  -- Build the combined observable family on `(Sites .d2 L × Fin 7) ⊕ (Region .d2 L × Region .d2 L)`
  let G : (Sites .d2 L × Fin 7) ⊕ (Region .d2 L × Region .d2 L) → NoReadObservable2D L p p₁ l l₁ :=
    Sum.elim (fun t => noReadCubeObs2DC p p₁ l l₁ D K τ η Z g t.1 t.2)
      (fun Y => costObs W q R μ δ τ Z g Y)
  have hG_small : ∀ j P, Integrable (fun ω =>
      partSpinLabelWeight P g ω * G j (.small P ω))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    rintro (⟨a, k⟩ | Y) P
    · have hi := integrable_part_cube_branch D K hR0 τ η Z g a P
      fin_cases k
      · exact hi.1
      · exact hi.2.1
      · exact hi.2.2.1
      · exact hi.2.2.2.1
      · exact hi.2.2.2.2.1
      · exact hi.2.2.2.2.2.1
      · exact hi.2.2.2.2.2.2
    · exact integrable_part_reductionCost W q R μ δ τ Z g Y P
  have hG_large : ∀ j P₁, Integrable (fun ω₁ =>
      partSpinLabelWeight P₁ g ω₁ * G j (.large P₁ ω₁))
      (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) := by
    rintro (⟨a, k⟩ | Y) P₁
    · have hi := integrable_part_cube_branch D K hR0 τ η Z g a P₁
      fin_cases k
      · exact hi.1
      · exact hi.2.1
      · exact hi.2.2.1
      · exact hi.2.2.2.1
      · exact hi.2.2.2.2.1
      · exact hi.2.2.2.2.2.1
      · exact hi.2.2.2.2.2.2
    · exact integrable_part_reductionCost W q R μ δ τ Z g Y P₁
  obtain ⟨n, ν, o, hpos, hex⟩ := finite_twoSize_law (p := p) (p₁ := p₁) (l := l) (l₁ := l₁)
    hunit G hG_small hG_large
  let X : NoReadSample2DC p p₁ l l₁ Z g := ⟨n, ν, o, hpos⟩
  have hCubes : X.Cubes D K τ η := fun a k => hex (.inl (a, k))
  have hExact : ExactCosts X W q R μ δ τ := fun Y => hex (.inr Y)
  -- Helper bound for the 50/50 trace-loss expectation on cubes below the hot threshold
  let coeff : ℝ := (partLossConst / τ ^ 2) * ε ^ 2 * C₂
  have hcoeff_out : coeff ≤ rhoStarConst .d2 * δ_out := by
    have hε_le : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hsq : ε ^ 2 ≤ ε₁ ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
    have hε₁_sq : ε₁ ^ 2 = rhoStarConst .d2 * δ_out / ((partLossConst / τ ^ 2) * C₂) :=
      Real.sq_sqrt (by positivity)
    calc coeff = ((partLossConst / τ ^ 2) * C₂) * ε ^ 2 := by dsimp only [coeff]; ring
      _ ≤ ((partLossConst / τ ^ 2) * C₂) * ε₁ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = rhoStarConst .d2 * δ_out := by
          rw [hε₁_sq]; field_simp [(show (partLossConst / τ ^ 2) * C₂ ≠ 0 by positivity)]
  have hcoeff_bad : 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
      (coeff * ((q : ℝ) / R) ^ Dim.d2.toNat) ≤ δ_β := by
    have hε_le : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hsq : ε ^ 2 ≤ ε₂ ^ 2 := pow_le_pow_left₀ hε_pos.le hε_le 2
    have hε₂_sq : ε₂ ^ 2 =
        δ_β / (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
          ((partLossConst / τ ^ 2) * C₂ * S ^ 2)) := Real.sq_sqrt (by positivity)
    have hq_sq : ((q : ℝ) / R) ^ Dim.d2.toNat ≤ S ^ 2 := by
      change ((q : ℝ) / R) ^ 2 ≤ S ^ 2
      exact pow_le_pow_left₀ (by positivity) hqS 2
    have hA_pos : 0 < 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
        ((partLossConst / τ ^ 2) * C₂ * S ^ 2) := by positivity
    calc 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
          (coeff * ((q : ℝ) / R) ^ Dim.d2.toNat)
        ≤ 2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
            (coeff * S ^ 2) := by gcongr
      _ = (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
            ((partLossConst / τ ^ 2) * C₂ * S ^ 2)) * ε ^ 2 := by dsimp only [coeff]; ring
      _ ≤ (2 * (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η) *
            ((partLossConst / τ ^ 2) * C₂ * S ^ 2)) * ε₂ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hA_pos.le
      _ = δ_β := by rw [hε₂_sq]; field_simp [hA_pos.ne']
  have hloss_bound : ∀ a ∈ corners .d2 L q,
      Absorb.fiveEnergy .d2 R q g a ≤ C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g →
      X.avg (noReadCubeObs2DC p p₁ l l₁ D K τ η Z g a 1) ≤
        coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by
    intro a ha hk
    rw [hCubes a 1]
    have hnsq_eq : nsq g = 1 := hunit
    have hk' : Absorb.fiveEnergy .d2 R q g a ≤ C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat := by
      have h1 : C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat * nsq g = C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat := by
        rw [hnsq_eq, mul_one]
      exact hk.trans_eq h1
    unfold noReadLabelMean2DC noReadCubeObs2DC
    dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsm := partSingleMean2D_traceLoss_le D hg hp h2lq hL_l hτ hR0 hscale_l ha
    have hlg := partSingleMean2D_traceLoss_le D hg hp₁ h2l₁q hL_l₁ hτ hR0 hscale_l₁ ha
    have hsq_l : ((l : ℝ) / R) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hl_R 2
    have hsq_l₁ : ((l₁ : ℝ) / R) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hl₁_R 2
    have hkin_nn := Absorb.ZCase.fiveEnergy_nonneg R q g a
    have hsm' : partSingleMean2DC p l g (fun P ω =>
        (partRawPair P g ω).localTrace
          (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) ≤
        coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by
      refine hsm.trans ?_
      calc (partLossConst / τ ^ 2) * ((l : ℝ) / R) ^ 2 * Absorb.fiveEnergy .d2 R q g a
          ≤ (partLossConst / τ ^ 2) * ε ^ 2 * (C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat) := by
            gcongr
        _ = coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by dsimp only [coeff]; ring
    have hlg' : partSingleMean2DC p₁ l₁ g (fun P₁ ω₁ =>
        (partRawPair P₁ g ω₁).localTrace
          (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P₁ Z ω₁)) ≤
        coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by
      refine hlg.trans ?_
      calc (partLossConst / τ ^ 2) * ((l₁ : ℝ) / R) ^ 2 * Absorb.fiveEnergy .d2 R q g a
          ≤ (partLossConst / τ ^ 2) * ε ^ 2 * (C₂ * ((q : ℝ) / R) ^ Dim.d2.toNat) := by
            gcongr
        _ = coeff * ((q : ℝ) / R) ^ Dim.d2.toNat := by dsimp only [coeff]; ring
    change (1 / 2 : ℝ) * partSingleMean2DC p l g (fun P ω =>
          (partRawPair P g ω).localTrace
            (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P Z ω)) +
        (1 / 2 : ℝ) * partSingleMean2DC p₁ l₁ g (fun P₁ ω₁ =>
          (partRawPair P₁ g ω₁).localTrace
            (Outside.lossRegion .d2 L q R w a \ partNoReadRegion τ P₁ Z ω₁)) ≤ _
    linarith [hsm', hlg']
  refine ⟨X, hCubes, hExact, ?_⟩
  refine ⟨fun a => betaNoRead2DC_nonneg p l q K τ η Z g a, ?_, ?_, ?_, ?_, ?_⟩
  · -- `raw_fits`
    intro i _ a ha
    rw [hRJ]
    have hpi := X.positive i
    cases ho : X.outcome i with
    | small P ω =>
      rw [ho] at hpi
      simpa [NoReadSample2DC.raw, outcomeRawPair, ho] using
        partRawPair_fits_kind D hJ hg ha P hpi
    | large P₁ ω₁ =>
      rw [ho] at hpi
      simpa [NoReadSample2DC.raw, outcomeRawPair, ho] using
        partRawPair_fits_kind D hJ hg ha P₁ hpi
  · -- `mean_occ_le`
    intro a ha
    have h0 := hCubes a 0
    refine le_of_eq (h0.trans ?_).symm
    change noReadLabelMean2DC p p₁ l l₁ g
      (fun o => Absorb.cubeOcc (outcomeRawPair g o) D R a) = _
    rw [hRJ]
    unfold noReadLabelMean2DC
    simp only [outcomeRawPair]
    rw [partSingleMean2D_cubeOcc D J ha g, partSingleMean2D_cubeOcc D J ha g]
    ring
  · -- `trunc_le_raw`
    intro i _ a ha
    cases ho : X.outcome i with
    | small P ω =>
      simpa [NoReadSample2DC.raw, NoReadSample2DC.cut, outcomeRawPair, outcomeTruncPair, ho] using
        part_cubeOcc_mask D hR0 ha P (partNoReadRegion τ P Z ω) g ω
    | large P₁ ω₁ =>
      simpa [NoReadSample2DC.raw, NoReadSample2DC.cut, outcomeRawPair, outcomeTruncPair, ho] using
        part_cubeOcc_mask D hR0 ha P₁ (partNoReadRegion τ P₁ Z ω₁) g ω₁
  · -- `outside_le`
    intro a ha hk
    have hc := (Finset.mem_filter.mp ha).1
    apply le_of_mul_le_mul_left _ (Outside.cube_mass_pos D hR0)
    rw [← Law.mean_scale]
    have hout : coeff * ((q : ℝ) / R) ^ Dim.d2.toNat ≤
        rhoStarConst .d2 * ((q : ℝ) / R) ^ Dim.d2.toNat * δ_out := by
      have := mul_le_mul_of_nonneg_right hcoeff_out (by positivity : 0 ≤ ((q : ℝ) / R) ^ Dim.d2.toNat)
      linarith
    refine le_trans ?_ ((hloss_bound a hc hk).trans hout)
    refine X.ν.mean_le fun i _ => ?_
    cases ho : X.outcome i with
    | small P ω =>
      simp only [NoReadSample2DC.raw, NoReadSample2DC.cut, outcomeRawPair, outcomeTruncPair,
        outcomeRegion, noReadCubeObs2DC, Matrix.cons_val_one, Matrix.cons_val_zero, ho]
      convert part_cubeOcc_loss_le D hR0 hw0 hc P (partNoReadRegion τ P Z ω) g ω
    | large P₁ ω₁ =>
      simp only [NoReadSample2DC.raw, NoReadSample2DC.cut, outcomeRawPair, outcomeTruncPair,
        outcomeRegion, noReadCubeObs2DC, Matrix.cons_val_one, Matrix.cons_val_zero, ho]
      convert part_cubeOcc_loss_le D hR0 hw0 hc P₁ (partNoReadRegion τ P₁ Z ω₁) g ω₁
  · -- `beta_le` (with `C_β = 2`, since `betaNoRead2DC = small ≤ 2 * (½ small + ½ large)`)
    intro a ha hk
    have hc := (Finset.mem_filter.mp ha).1
    let c_ov := (360 : ℝ) ^ Dim.d2.toNat * Outside.cellBadConst .d2 w (2 * η)
    have hc_ov_nn : 0 ≤ c_ov := by positivity
    have h2_beta : betaNoRead2DC p l q K τ η Z g a ≤
        2 * X.avg (noReadCubeObs2DC p p₁ l l₁ D K τ η Z g a 2) := by
      rw [hCubes a 2]
      unfold noReadLabelMean2DC noReadCubeObs2DC
      dsimp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hlarge_nn : 0 ≤ betaNoRead2DC p₁ l₁ q K τ η Z g a :=
        betaNoRead2DC_nonneg p₁ l₁ q K τ η Z g a
      change betaNoRead2DC p l q K τ η Z g a ≤
        2 * ((1 / 2 : ℝ) * betaNoRead2DC p l q K τ η Z g a +
          (1 / 2 : ℝ) * betaNoRead2DC p₁ l₁ q K τ η Z g a)
      linarith
    have hpt_avg : X.avg (noReadCubeObs2DC p p₁ l l₁ D K τ η Z g a 2) ≤
        X.ν.mean (fun i => K.badCharge η (X.cut τ i) (enlarged .d2 L q a)) +
          c_ov * X.avg (noReadCubeObs2DC p p₁ l l₁ D K τ η Z g a 1) := by
      unfold NoReadSample2DC.avg
      rw [← Law.mean_scale, ← Law.mean_add]
      refine X.ν.mean_le fun i _ => ?_
      cases ho : X.outcome i with
      | small P ω =>
        have hu := part_untruncBadCharge_pointwise_le hR0 hw0 hwR1 h2η K P
          (partNoReadRegion τ P Z ω) (enlarged .d2 L q a) g ω
        dsimp only at hu
        rw [show 2 * η / 2 = η by ring] at hu
        simp only [NoReadSample2DC.cut, outcomeRawPair, outcomeTruncPair, outcomeRegion,
          noReadCubeObs2DC, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.head_cons, Matrix.tail_cons, Outside.lossRegion, c_ov, ho]
        convert hu
      | large P₁ ω₁ =>
        have hu := part_untruncBadCharge_pointwise_le hR0 hw0 hwR1 h2η K P₁
          (partNoReadRegion τ P₁ Z ω₁) (enlarged .d2 L q a) g ω₁
        dsimp only at hu
        rw [show 2 * η / 2 = η by ring] at hu
        simp only [NoReadSample2DC.cut, outcomeRawPair, outcomeTruncPair, outcomeRegion,
          noReadCubeObs2DC, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
          Matrix.head_cons, Matrix.tail_cons, Outside.lossRegion, c_ov, ho]
        convert hu
    have hloss_mul : 2 * (c_ov * X.avg (noReadCubeObs2DC p p₁ l l₁ D K τ η Z g a 1)) ≤ δ_β := by
      have h1 := mul_le_mul_of_nonneg_left (hloss_bound a hc hk) hc_ov_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      refine h2.trans ?_
      dsimp only [c_ov]
      linarith [hcoeff_bad]
    linarith [h2_beta, hpt_avg, hloss_mul]

end SquareTJ.PlanarZ
