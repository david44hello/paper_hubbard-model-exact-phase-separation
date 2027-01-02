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

/-! ### Part 1: `PartDraw` trace identities, integrability, and Fubini -/

section PartDrawIntegrability

variable {L p l : ℕ} [NeZero L] [NeZero p]

private lemma absorb_scalePair_eq_out (pf : Pair .d2 L) (u : Sites .d2 L → ℝ)
    (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) :
    Absorb.scalePair pf u hu = Outside.scalePair pf u hu := rfl

private lemma measurable_part_pair_family_2d (P : PartDraw .d2 L p l)
    (pfam : (CellIndex .d2 p → Label (Sites .d2 L)) → Pair .d2 L)
    (Ω₀ : Region .d2 L) (hΩ : ∀ ω, (pfam ω).Ω = Ω₀)
    (hχ : ∀ ω, (pfam ω).χ = partLabelSpinor P ω)
    (hΓ : ∀ a b : Orb .d2 L, Measurable fun ω => (pfam ω).Γ a b)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    Measurable (fun ω => (pfam ω).localTrace Y) ∧
    Measurable (fun ω => (pfam ω).q W R Y) ∧
    Measurable (fun ω => (pfam ω).qbar W R Y) ∧
    Measurable (fun ω => (pfam ω).excess W R μ Y) := by
  have hre : ∀ a b : Orb .d2 L, Measurable fun ω => ((pfam ω).Γ a b).re := fun a b =>
    Complex.continuous_re.measurable.comp (hΓ a b)
  have htr : Measurable fun ω => (pfam ω).localTrace Y := by
    unfold Pair.localTrace
    exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => hre (x, i) (x, i)
  have hline_meas : ∀ (z : Sites .d2 L) (i j : Fin 2),
      Measurable fun ω => (pfam ω).line z i j := by
    intro z i j
    have heq : (fun ω => (pfam ω).line z i j) =
        fun ω => rankOneProj (partLabelSpinor P ω z) i j := by
      funext ω; simp [Pair.line, hχ ω]
    rw [heq]
    unfold rankOneProj
    simp only [Matrix.of_apply, RCLike.star_def]
    exact (measurable_partLabelSpinor P z i).mul
      (Complex.continuous_conj.measurable.comp (measurable_partLabelSpinor P z j))
  have hprojDist_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y) := by
    intro x y
    unfold HubbardPlane.projDist
    refine measurable_const.sub (Complex.continuous_re.measurable.comp ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
      (hline_meas x i k).mul (hline_meas y k i)
  have hmulVec_meas : ∀ (M : (CellIndex .d2 p → Label (Sites .d2 L)) → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ i j, Measurable fun ω => M ω i j) →
      ∀ x y : Sites .d2 L,
        Measurable fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 (M ω *ᵥ (pfam ω).deltaColumn x y k) := by
    intro M hM x y
    have heq : (fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 (M ω *ᵥ (pfam ω).deltaColumn x y k)) =
        fun ω => ∑ i : Fin 2, (∑ j₁ : Fin 2, ∑ j₂ : Fin 2,
          M ω i j₁ * star (M ω i j₂) *
            ((pfam ω).Γ (y, j₁) (y, j₂) - (pfam ω).Γ (y, j₁) (x, j₂) -
             (pfam ω).Γ (x, j₁) (y, j₂) + (pfam ω).Γ (x, j₁) (x, j₂))).re := by
      funext ω; exact Outside.sum_sq2_mulVec_deltaColumn (pfam ω) (M ω) x y
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Complex.continuous_re.measurable.comp ?_
    refine Finset.measurable_sum _ fun j₁ _ => Finset.measurable_sum _ fun j₂ _ => ?_
    refine ((hM i j₁).mul (Complex.continuous_conj.measurable.comp (hM i j₂))).mul ?_
    exact (((hΓ (y, j₁) (y, j₂)).sub (hΓ (y, j₁) (x, j₂))).sub (hΓ (x, j₁) (y, j₂))).add
      (hΓ (x, j₁) (x, j₂))
  have hsq2_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => ∑ k : Orb .d2 L, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k) := by
    intro x y
    simpa using hmulVec_meas (fun _ => 1) (fun _ _ => measurable_const) x y
  have hbf_meas : ∀ x y : Sites .d2 L,
      Measurable fun ω => ∑ k : Orb .d2 L,
        (pfam ω).bondForm W x y ((pfam ω).deltaColumn x y k) := by
    intro x y
    have heq : (fun ω => ∑ k : Orb .d2 L, (pfam ω).bondForm W x y ((pfam ω).deltaColumn x y k)) =
        fun ω =>
          if W.δ ^ 2 < HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y) then
            ∑ k, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k)
          else
            W.α * (∑ k, HubbardTexture.sq2 ((pfam ω).deltaColumn x y k)) +
              (1 - W.α) / 2 *
                ((∑ k, HubbardTexture.sq2 ((pfam ω).line x *ᵥ (pfam ω).deltaColumn x y k)) +
                 (∑ k, HubbardTexture.sq2 ((pfam ω).line y *ᵥ (pfam ω).deltaColumn x y k))) := by
      funext ω
      unfold Pair.bondForm
      by_cases hc : W.δ ^ 2 < HubbardPlane.projDist ((pfam ω).line x) ((pfam ω).line y)
      · simp only [true_and, ite_eq_left hc]
      · simp only [true_and, ite_eq_right hc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [heq]
    refine Measurable.ite (measurableSet_lt measurable_const (hprojDist_meas x y)) (hsq2_meas x y) ?_
    exact (measurable_const.mul (hsq2_meas x y)).add
      (measurable_const.mul ((hmulVec_meas (fun ω => (pfam ω).line x) (hline_meas x) x y).add
        (hmulVec_meas (fun ω => (pfam ω).line y) (hline_meas y) x y)))
  have hq : Measurable fun ω => (pfam ω).q W R Y := by
    unfold Pair.q HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hsq2_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hqbar : Measurable fun ω => (pfam ω).qbar W R Y := by
    unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted
    refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun i _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun t _ => measurable_const.mul ?_
    refine Finset.measurable_sum _ fun x _ => ?_
    by_cases hy : x + Pi.single a (t : ZMod L) ∈ Y
    · simp only [hy, ↓reduceIte]; exact hbf_meas x _
    · simp only [hy, ↓reduceIte]; exact measurable_const
  have hexcess : Measurable fun ω => (pfam ω).excess W R μ Y := by
    have heq : (fun ω => (pfam ω).excess W R μ Y) =
        fun ω => (pfam ω).qbar W R Y - R ^ 2 * μ * (pfam ω).localTrace Y +
          exchangeDensity Dim.d2.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat := by
      funext ω; unfold Pair.excess; rw [hΩ ω]
    rw [heq]
    exact (hqbar.sub (measurable_const.mul htr)).add measurable_const
  exact ⟨htr, hq, hqbar, hexcess⟩

private lemma pair_localTrace_nonneg_le_2d (pf : Pair .d2 L) (Y : Region .d2 L) :
    0 ≤ pf.localTrace Y ∧ pf.localTrace Y ≤ (Y.card : ℝ) := by
  refine ⟨Finset.sum_nonneg fun x _ => Absorb.site_diag_nonneg pf x, ?_⟩
  calc pf.localTrace Y ≤ ∑ _x ∈ Y, (1 : ℝ) := Finset.sum_le_sum fun x _ => pf.row_mass x
    _ = (Y.card : ℝ) := by simp

private lemma pair_q_nonneg_le_2d (pf : Pair .d2 L) (W : Window) (R : ℝ) (Y : Region .d2 L) :
    0 ≤ pf.q W R Y ∧ pf.q W R Y ≤ 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
  have hshift_bd : ∀ (a : Fin Dim.d2.toNat) (t : ℕ), 1 ≤ t →
      0 ≤ pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a t ∧
      pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a t ≤ 4 * R ^ 2 * (Y.card : ℝ) := by
    intro a t ht
    refine ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun x _ => by
      dsimp only; split_ifs
      · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
      · exact le_rfl), ?_⟩
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hRt : (R / (t : ℝ)) ^ 2 ≤ R ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg R) (one_le_pow₀ ht1)
    have hper_x : ∀ x y : Sites .d2 L,
        ∑ k : Orb .d2 L, HubbardTexture.sq2 (pf.deltaColumn x y k) ≤ 4 := by
      intro x y
      calc ∑ k, HubbardTexture.sq2 (pf.deltaColumn x y k)
          ≤ ∑ k, (2 * HubbardTexture.sq2 (fun j => pf.F (y, j) k) +
              2 * HubbardTexture.sq2 (fun j => pf.F (x, j) k)) :=
            Finset.sum_le_sum fun k _ => by
              unfold Pair.deltaColumn HubbardTexture.sq2
              have h0 : ‖pf.F (y, 0) k - pf.F (x, 0) k‖ ^ 2 ≤
                  2 * ‖pf.F (y, 0) k‖ ^ 2 + 2 * ‖pf.F (x, 0) k‖ ^ 2 := by
                have h1 := norm_sub_le (pf.F (y, 0) k) (pf.F (x, 0) k)
                nlinarith [sq_nonneg (‖pf.F (y, 0) k‖ - ‖pf.F (x, 0) k‖),
                  norm_nonneg (pf.F (y, 0) k - pf.F (x, 0) k)]
              have h1 : ‖pf.F (y, 1) k - pf.F (x, 1) k‖ ^ 2 ≤
                  2 * ‖pf.F (y, 1) k‖ ^ 2 + 2 * ‖pf.F (x, 1) k‖ ^ 2 := by
                have h2 := norm_sub_le (pf.F (y, 1) k) (pf.F (x, 1) k)
                nlinarith [sq_nonneg (‖pf.F (y, 1) k‖ - ‖pf.F (x, 1) k‖),
                  norm_nonneg (pf.F (y, 1) k - pf.F (x, 1) k)]
              simp only [Fin.sum_univ_two]
              linarith
        _ = 2 * (∑ i, (pf.Γ (y, i) (y, i)).re) + 2 * (∑ i, (pf.Γ (x, i) (x, i)).re) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              pf.row_identity, pf.row_identity]
        _ ≤ 2 * 1 + 2 * 1 := by linarith [pf.row_mass y, pf.row_mass x]
        _ = 4 := by norm_num
    unfold Pair.shifted
    calc
      (R / (t : ℝ)) ^ 2 * ∑ x ∈ Y,
          (if x + (Pi.single a (t : ZMod L) : Sites .d2 L) ∈ Y then
            ∑ k, HubbardTexture.sq2 (pf.deltaColumn x (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) k) else 0)
        ≤ R ^ 2 * ∑ _x ∈ Y, (4 : ℝ) := by
          refine mul_le_mul hRt (Finset.sum_le_sum fun x _ => ?_)
            (Finset.sum_nonneg fun x _ => by
              split_ifs
              · exact Finset.sum_nonneg fun _ _ => HubbardTexture.sq2_nonneg _
              · exact le_rfl) (sq_nonneg R)
          split_ifs
          · exact hper_x _ _
          · norm_num
      _ = 4 * R ^ 2 * (Y.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  constructor
  · unfold Pair.q
    refine Finset.sum_nonneg fun a _ => ?_
    change 0 ≤ HubbardTexture.scaleAvg W.n W.s _
    have h0 : (0 : ℝ) = HubbardTexture.scaleAvg W.n W.s (fun _ => (0 : ℝ)) := by
      have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => (0 : ℝ)) 0 0
      simpa using h.symm
    rw [h0]
    exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ =>
      (hshift_bd a t (W.first.trans htlo)).1
  · unfold Pair.q
    calc
      ∑ a : Fin Dim.d2.toNat, HubbardFerro.scaleAvg W.n W.s
          (pf.shifted Y R (fun _ _ => HubbardTexture.sq2) a)
        ≤ ∑ _a : Fin Dim.d2.toNat, (4 * R ^ 2 * (Y.card : ℝ)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          change HubbardTexture.scaleAvg W.n W.s _ ≤ _
          have hconst : 4 * R ^ 2 * (Y.card : ℝ) =
              HubbardTexture.scaleAvg W.n W.s (fun _ => 4 * R ^ 2 * (Y.card : ℝ)) := by
            have h := HubbardTexture.scaleAvg_affine W.n W.s W.blocks W.first (fun _ => (0 : ℝ))
              0 (4 * R ^ 2 * (Y.card : ℝ))
            simpa using h.symm
          rw [hconst]
          exact HubbardTexture.scaleAvg_mono W.n W.s fun t htlo _ =>
            (hshift_bd a t (W.first.trans htlo)).2
      _ = 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp [Dim.toReal, Dim.toNat]; ring

lemma pair_qbar_nonneg_le_2d (pf : Pair .d2 L) (W : Window) (R : ℝ) (Y : Region .d2 L) :
    0 ≤ pf.qbar W R Y ∧ pf.qbar W R Y ≤ 4 * Dim.d2.toReal * R ^ 2 * (Y.card : ℝ) := by
  have hq := pair_q_nonneg_le_2d pf W R Y
  have hqb := pf.qbar_bounds W R Y
  exact ⟨(mul_nonneg W.elliptic.le hq.1).trans hqb.1, hqb.2.trans hq.2⟩

lemma integrable_part_scalePair_rawPair_all (P : PartDraw .d2 L p l)
    (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partRawPair P φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  have hpf_Ω : ∀ ω, (pf ω).Ω = Finset.univ := fun _ => rfl
  have hpf_χ : ∀ ω, (pf ω).χ = partLabelSpinor P ω := fun _ => rfl
  have hm := measurable_part_pair_family_2d P pf Finset.univ hpf_Ω hpf_χ
    (fun a b => by
      have heq : (fun ω => (pf ω).Γ a b) =
          fun ω => (u a.1 : ℂ) * partRawDensityMatrix P φ ω a b * (u b.1 : ℂ) := by
        funext ω; dsimp only [pf]; rw [absorb_scalePair_eq_out, Outside.scalePair_Γ_apply, partRawPair_Γ]
      rw [heq]
      exact (measurable_const.mul (measurable_partRawDensityMatrix P φ a b)).mul measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m :=
    integrable_part_weighted_bounded P φ hm.1 fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le_2d (pf ω) Y).1]
      exact (pair_localTrace_nonneg_le_2d (pf ω) Y).2
  have hq_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.1 fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_q_nonneg_le_2d (pf ω) W R Y).2
  have hqb_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.2.1 fun ω => by
      rw [abs_of_nonneg (pair_qbar_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_qbar_nonneg_le_2d (pf ω) W R Y).2
  have hex_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
    have heq : (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) =
        fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y -
          (R ^ 2 * μ) * (partSpinLabelWeight P φ ω * (pf ω).localTrace Y) +
          (exchangeDensity Dim.d2.toNat * ((Finset.univ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat) *
            partSpinLabelWeight P φ ω := by
      funext ω; unfold Pair.excess; rw [hpf_Ω ω]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_partSpinLabelWeight P φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

lemma integrable_part_scalePair_truncPair_all (P : PartDraw .d2 L p l) (Ω₀ : Region .d2 L)
    (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  have hpf_Ω : ∀ ω, (pf ω).Ω = Ω₀ := fun ω => by
    dsimp only [pf]; rw [absorb_scalePair_eq_out, Outside.scalePair_Ω, partTruncPair_Ω]
  have hpf_χ : ∀ ω, (pf ω).χ = partLabelSpinor P ω := fun _ => rfl
  have hm := measurable_part_pair_family_2d P pf Ω₀ hpf_Ω hpf_χ
    (fun a b => by
      have heq : (fun ω => (pf ω).Γ a b) =
          fun ω => if a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀ then
            (u a.1 : ℂ) * partRawDensityMatrix P φ ω a b * (u b.1 : ℂ) else 0 := by
        funext ω; dsimp only [pf]
        rw [absorb_scalePair_eq_out, Outside.scalePair_Γ_apply, partTruncPair_Γ_apply]
        split_ifs <;> ring
      rw [heq]
      by_cases hab : a.1 ∈ Ω₀ ∧ b.1 ∈ Ω₀
      · simp only [hab, and_self, ↓reduceIte]
        exact (measurable_const.mul (measurable_partRawDensityMatrix P φ a b)).mul measurable_const
      · simp only [hab, ↓reduceIte]; exact measurable_const)
    W R μ Y
  have htr_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m :=
    integrable_part_weighted_bounded P φ hm.1 fun ω => by
      rw [abs_of_nonneg (pair_localTrace_nonneg_le_2d (pf ω) Y).1]
      exact (pair_localTrace_nonneg_le_2d (pf ω) Y).2
  have hq_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.1 fun ω => by
      rw [abs_of_nonneg (pair_q_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_q_nonneg_le_2d (pf ω) W R Y).2
  have hqb_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m :=
    integrable_part_weighted_bounded P φ hm.2.2.1 fun ω => by
      rw [abs_of_nonneg (pair_qbar_nonneg_le_2d (pf ω) W R Y).1]
      exact (pair_qbar_nonneg_le_2d (pf ω) W R Y).2
  have hex_i : Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
    have heq : (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) =
        fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y -
          (R ^ 2 * μ) * (partSpinLabelWeight P φ ω * (pf ω).localTrace Y) +
          (exchangeDensity Dim.d2.toNat * ((Ω₀ ∩ Y).card : ℝ) / R ^ Dim.d2.toNat) *
            partSpinLabelWeight P φ ω := by
      funext ω; unfold Pair.excess; rw [hpf_Ω ω]; ring
    rw [heq]
    exact (hqb_i.sub (htr_i.const_mul _)).add
      (((integral_partSpinLabelWeight P φ).1).const_mul _)
  exact ⟨htr_i, hq_i, hqb_i, hex_i⟩

lemma integrable_part_scalePair_noReadTrunc_all (τ : ℝ) (P : PartDraw .d2 L p l)
    (Z : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partTruncPair P (partNoReadRegion τ P Z ω) φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  refine ⟨integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).localTrace Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).1),
    integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).q W R Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).2.1),
    integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).qbar W R Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).2.2.1),
    integrable_part_by_region τ P Z (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P Ω₀ φ ω) u hu).excess W R μ Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P Ω₀ φ u hu W R μ Y).2.2.2)⟩

lemma partSingleMean2D_scalePair_rawPair_localTrace_univ
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (f : CWave .d2 L) :
    partSingleMean2DC p l f
      (fun P ω => (Absorb.scalePair (partRawPair P f ω) ϕ hϕ).localTrace Finset.univ) =
    Absorb.ZCase.weightedOccupation ϕ f := by
  unfold partSingleMean2DC
  have hP : ∀ P : PartDraw .d2 L p l,
      (∫ ω, partSpinLabelWeight P f ω *
        (Absorb.scalePair (partRawPair P f ω) ϕ hϕ).localTrace Finset.univ
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) = Absorb.ZCase.weightedOccupation ϕ f := by
    intro P
    let φ := f
    have htr : ∀ ω, partSpinLabelWeight P φ ω *
        (Absorb.scalePair (partRawPair P φ ω) ϕ hϕ).localTrace Finset.univ =
        ∑ X : Finset (Sites .d2 L), blockCount ϕ X * ‖partLabelAmp P φ ω X‖ ^ 2 := by
      intro ω
      rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
      exact partSpinLabelWeight_mul_partRawPair_trace P φ ω (fun x => ϕ x ^ 2)
    rw [integral_congr_ae (Filter.Eventually.of_forall htr),
      (integral_partLabelAmp_holes_expect P φ (fun X => blockCount ϕ X)).2]
    change _ = Outside.weightedOccupation ϕ f
    rw [Outside.weightedOccupation_eq_blockCount]
  have hmean : (uniformLaw (PartDraw .d2 L p l)).mean (fun P =>
      ∫ ω, partSpinLabelWeight P f ω *
        (Absorb.scalePair (partRawPair P f ω) ϕ hϕ).localTrace Finset.univ
        ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) =
      (uniformLaw (PartDraw .d2 L p l)).mean (fun _ => Absorb.ZCase.weightedOccupation ϕ f) := by
    congr 1; funext P; exact hP P
  exact hmean.trans ((uniformLaw (PartDraw .d2 L p l)).mean_const _)

lemma partSingleMean2D_rawPair_localTrace (B : Region .d2 L) (f : CWave .d2 L) :
    partSingleMean2DC p l f (fun P ω => (partRawPair P f ω).localTrace B) =
    occupation .d2 B f := by
  have h1 := partSingleMean2D_scalePair_rawPair_localTrace_univ (p := p) (l := l)
    (Outside.regionInd B) (Outside.regionInd_mem_Icc B) f
  have hlhs : partSingleMean2DC p l f (fun P ω => (partRawPair P f ω).localTrace B) =
      partSingleMean2DC p l f (fun P ω =>
        (Absorb.scalePair (partRawPair P f ω)
          (Outside.regionInd B) (Outside.regionInd_mem_Icc B)).localTrace Finset.univ) := by
    refine congrArg (partSingleMean2DC p l f) (funext fun P => funext fun ω => ?_)
    rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
    unfold Pair.localTrace
    have hcongr : (∑ x : Sites .d2 L, Outside.regionInd B x ^ 2 *
        ∑ i : Fin 2, ((partRawPair P f ω).Γ (x, i) (x, i)).re) =
        ∑ x : Sites .d2 L, if x ∈ B then
          ∑ i : Fin 2, ((partRawPair P f ω).Γ (x, i) (x, i)).re else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ B <;> simp [Outside.regionInd, hx]
    rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hrhs : Absorb.ZCase.weightedOccupation (Outside.regionInd B) f = occupation .d2 B f := by
    rw [← Absorb.ZCase.sum_siteOccupation_eq B f]
    unfold Absorb.ZCase.weightedOccupation
    have hcongr : (∑ x : Sites .d2 L, Outside.regionInd B x ^ 2 * Absorb.ZCase.siteOccupation x f) =
        ∑ x : Sites .d2 L, if x ∈ B then Absorb.ZCase.siteOccupation x f else 0 :=
      Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ B <;> simp [Outside.regionInd, hx]
    rw [hcongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hlhs, h1, hrhs]

lemma partSingleMean2D_scalePair_rawPair_localTrace_le (B : Region .d2 L)
    (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1) (f : CWave .d2 L) :
    partSingleMean2DC p l f
      (fun P ω => (Absorb.scalePair (partRawPair P f ω) ϕ hϕ).localTrace B) ≤
    occupation .d2 B f := by
  rw [← partSingleMean2D_rawPair_localTrace (p := p) (l := l) B f]
  unfold partSingleMean2DC
  refine (uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ => ?_
  have hi_sc := (integrable_part_scalePair_rawPair_all P f ϕ hϕ
    ⟨1, 1, le_rfl, le_rfl, 1 / 2, by norm_num, by norm_num, 1 / 16, by norm_num, by norm_num⟩ 1 0 B).1
  have h1_mem : ∀ x : Sites .d2 L, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hi_raw : Integrable (fun ω => partSpinLabelWeight P f ω *
      (partRawPair P f ω).localTrace B)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
    have h1 := (integrable_part_scalePair_rawPair_all P f (fun _ => 1) h1_mem
      ⟨1, 1, le_rfl, le_rfl, 1 / 2, by norm_num, by norm_num, 1 / 16, by norm_num, by norm_num⟩ 1 0 B).1
    refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [absorb_scalePair_eq_out, Outside.scalePair_localTrace]
    simp [Pair.localTrace]
  refine integral_mono hi_sc hi_raw fun ω => mul_le_mul_of_nonneg_left ?_
    (partSpinLabelWeight_nonneg P f ω)
  dsimp only
  rw [absorb_scalePair_eq_out]
  exact Outside.scalePair_localTrace_le _ ϕ hϕ B

lemma partSingleMean2D_scalePair_qbar_congr (f : CWave .d2 L)
    {u₁ u₂ : Sites .d2 L → ℝ}
    (hu₁ : ∀ x, u₁ x ∈ Set.Icc (0 : ℝ) 1) (hu₂ : ∀ x, u₂ x ∈ Set.Icc (0 : ℝ) 1)
    (heq : u₁ = u₂) (W : Window) (R : ℝ) (Y : Region .d2 L) :
    partSingleMean2DC p l f (fun P ω =>
      (Absorb.scalePair (partRawPair P f ω) u₁ hu₁).qbar W R Y) =
    partSingleMean2DC p l f (fun P ω =>
      (Absorb.scalePair (partRawPair P f ω) u₂ hu₂).qbar W R Y) := by
  subst heq; rfl

lemma partSingleMean2D_add (f : CWave .d2 L)
    (F G : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ P, Integrable (fun ω => partSpinLabelWeight P f ω * F P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hG : ∀ P, Integrable (fun ω => partSpinLabelWeight P f ω * G P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p))) :
    partSingleMean2DC p l f (fun P ω => F P ω + G P ω) =
      partSingleMean2DC p l f F + partSingleMean2DC p l f G := by
  unfold partSingleMean2DC Law.mean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hadd : (fun ω => partSpinLabelWeight P f ω * (F P ω + G P ω)) =
      fun ω => partSpinLabelWeight P f ω * F P ω +
        partSpinLabelWeight P f ω * G P ω := by
    funext ω; ring
  dsimp only
  rw [← mul_add]; congr 1
  rw [hadd]
  exact integral_add (hF P) (hG P)

lemma partSingleMean2D_sub (f : CWave .d2 L)
    (F G : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ P, Integrable (fun ω => partSpinLabelWeight P f ω * F P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hG : ∀ P, Integrable (fun ω => partSpinLabelWeight P f ω * G P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p))) :
    partSingleMean2DC p l f (fun P ω => F P ω - G P ω) =
      partSingleMean2DC p l f F - partSingleMean2DC p l f G := by
  unfold partSingleMean2DC Law.mean
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hsub : (fun ω => partSpinLabelWeight P f ω * (F P ω - G P ω)) =
      fun ω => partSpinLabelWeight P f ω * F P ω -
        partSpinLabelWeight P f ω * G P ω := by
    funext ω; ring
  dsimp only
  rw [← mul_sub]; congr 1
  rw [hsub]
  exact integral_sub (hF P) (hG P)

lemma partSingleMean2D_scale (f : CWave .d2 L) (c : ℝ)
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ) :
    partSingleMean2DC p l f (fun P ω => c * F P ω) = c * partSingleMean2DC p l f F := by
  unfold partSingleMean2DC Law.mean
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hmul : (fun ω => partSpinLabelWeight P f ω * (c * F P ω)) =
      fun ω => c * (partSpinLabelWeight P f ω * F P ω) := by
    funext ω; ring
  dsimp only
  rw [hmul, integral_const_mul]; ring

lemma partSingleMean2D_mono (f : CWave .d2 L)
    (F G : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ P, Integrable (fun ω => partSpinLabelWeight P f ω * F P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hG : ∀ P, Integrable (fun ω => partSpinLabelWeight P f ω * G P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)))
    (hle : ∀ P ω, F P ω ≤ G P ω) :
    partSingleMean2DC p l f F ≤ partSingleMean2DC p l f G := by
  unfold partSingleMean2DC
  refine (uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ =>
    integral_mono (hF P) (hG P) fun ω =>
      mul_le_mul_of_nonneg_left (hle P ω) (partSpinLabelWeight_nonneg P f ω)

lemma partSingleMean2D_comm_lawMean {α : Type} [Fintype α] (π : Law α) (f : CWave .d2 L)
    (F : α → PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ)
    (hF : ∀ a P, Integrable (fun ω => partSpinLabelWeight P f ω * F a P ω)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p))) :
    π.mean (fun a => partSingleMean2DC p l f (F a)) =
      partSingleMean2DC p l f (fun P ω => π.mean (fun a => F a P ω)) := by
  unfold partSingleMean2DC Law.mean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hpush : (∑ a : α, π.weight a * ((uniformLaw (PartDraw .d2 L p l)).weight P *
        ∫ ω, partSpinLabelWeight P f ω * F a P ω
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p))) =
      (uniformLaw (PartDraw .d2 L p l)).weight P *
        ∑ a : α, ∫ ω, π.weight a * (partSpinLabelWeight P f ω * F a P ω)
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul]; ring
  refine hpush.trans ?_
  rw [← integral_finsetSum Finset.univ fun a _ => (hF a P).const_mul (π.weight a)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  exact Finset.sum_congr rfl fun a _ => by ring

end PartDrawIntegrability

/-! ### Part 2: Step 4 exact `Statements2D.chiHatQ` partition of unity & physical Eq. `(7.10)` -/

section PhysicalChiHatStep4

variable {L q : ℕ} [NeZero L]

/-- Concrete Step 4 partition of unity using the exact physical `Statements2D.chiHatQ` cutoff:
* `some Q ↦ chiHatQ q Q.1` (`1` on `3Q`, vanishes outside `5Q`, `≤ 2 / q`-Lipschitz),
* `none   ↦ fun x => ∏ Q ∈ A', chiHatQCompl q Q.1 x` (`sin(θ_Q)` on the unique active cube, `1` elsewhere). -/
def partStep4Chi (q : ℕ) (A' : Finset (Sites .d2 L)) : Option A' → Sites .d2 L → ℝ
  | some Q => chiHatQ q Q.1
  | none => fun x => ∏ Q ∈ A', chiHatQCompl q Q x

lemma chiHatQCompl_mem_Icc (q : ℕ) (Q x : Sites .d2 L) :
    chiHatQCompl q Q x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := chiHatProfile_mem_Icc (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
  unfold chiHatQCompl chiHatAngle
  exact ⟨Real.sin_nonneg_of_mem_Icc ⟨h0, by linarith [Real.pi_pos]⟩, Real.sin_le_one _⟩

lemma partStep4Chi_mem_Icc (q : ℕ) (A' : Finset (Sites .d2 L)) (j : Option A') (x : Sites .d2 L) :
    partStep4Chi q A' j x ∈ Set.Icc (0 : ℝ) 1 := by
  cases j with
  | some Q => exact chiHatQ_mem_Icc q Q.1 x
  | none =>
    refine ⟨Finset.prod_nonneg fun Q _ => (chiHatQCompl_mem_Icc q Q x).1, ?_⟩
    change (∏ Q ∈ A', chiHatQCompl q Q x) ≤ 1
    exact Finset.induction_on A' (by simp) fun a s ha ih => by
      rw [Finset.prod_insert ha]
      exact mul_le_one₀ (chiHatQCompl_mem_Icc q a x).2
        (Finset.prod_nonneg fun Q _ => (chiHatQCompl_mem_Icc q Q x).1) ih

lemma chiHatQCompl_eq_one_of_chiHatQ_eq_zero {Q x : Sites .d2 L}
    (h0 : chiHatQ q Q x = 0) : chiHatQCompl q Q x = 1 := by
  have hsq := chiHatQ_sq_add_compl_sq q Q x
  rw [h0, zero_pow two_ne_zero, zero_add] at hsq
  have hnn := (chiHatQCompl_mem_Icc q Q x).1
  nlinarith [sq_nonneg (chiHatQCompl q Q x - 1)]

lemma chiHatQ_ne_zero_corner_dist (hq : 0 < q) (hL : q ∣ L)
    {Q x : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) (hne : chiHatQ q Q x ≠ 0) :
    torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q := by
  have hlt_r : (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) < (3 * (q : ℝ)) / 4 := by
    by_contra hge
    exact hne (chiHatQ_eq_zero_of_far hq (le_of_not_gt hge))
  have hlt_nat : Whitney.torusDist (enlarged .d2 L q Q) x < q := by
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have : (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) < (q : ℝ) := by linarith only [hlt_r, hq0]
    exact_mod_cast this
  have hQ_cube : Q ∈ cube q Q :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ Q, fun _ => by simp [hq]⟩
  have hUne : (enlarged .d2 L q Q).Nonempty :=
    ⟨Q, Finset.mem_biUnion.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ, by simp⟩, hQ_cube⟩⟩
  obtain ⟨z, hzU, hdz⟩ := Whitney.exists_mem_torusDist hUne x
  obtain ⟨b, hb_f, hzb⟩ := Finset.mem_biUnion.mp hzU
  obtain ⟨hbc, hbQ⟩ := Finset.mem_filter.mp hb_f
  have hxc : Whitney.cornerOf q x ∈ corners .d2 L q := Whitney.cornerOf_mem_corners x
  have hxz : torusMaxDist x z ≤ 1 * q := by
    rw [← hdz, one_mul]
    exact hlt_nat.le
  have hxb : torusMaxDist (Whitney.cornerOf q x) b ≤ 1 * q :=
    Absorb.torusMaxDist_corners_le_of_mem_cube hq hL hxc hbc
      (Whitney.mem_cube_cornerOf hq x) hzb hxz
  have htri := Whitney.torusMaxDist_triangle (Whitney.cornerOf q x) b Q
  omega

lemma mul_chiHatQ_eq (hq : 0 < q) (hL : q ∣ L)
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q)
    {φ : Sites .d2 L → ℝ} (hφ1 : ∀ x, torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q → φ x = 1)
    (x : Sites .d2 L) :
    φ x * chiHatQ q Q x = chiHatQ q Q x := by
  by_cases h0 : chiHatQ q Q x = 0
  · simp [h0]
  · rw [hφ1 x (chiHatQ_ne_zero_corner_dist hq hL hQ h0), one_mul]

lemma partStep4Chi_at_most_one (hq : 0 < q) (hL : q ∣ L)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (x : Sites .d2 L) {Q₁ Q₂ : Sites .d2 L} (hQ₁ : Q₁ ∈ A') (hQ₂ : Q₂ ∈ A')
    (h1 : chiHatQ q Q₁ x ≠ 0) (h2 : chiHatQ q Q₂ x ≠ 0) :
    Q₁ = Q₂ := by
  by_contra hne
  have hd1 := chiHatQ_ne_zero_corner_dist hq hL (hA' hQ₁) h1
  have hd2 := chiHatQ_ne_zero_corner_dist hq hL (hA' hQ₂) h2
  have h12 := hsep Q₁ hQ₁ Q₂ hQ₂ hne
  have htri := Whitney.torusMaxDist_triangle Q₁ (Whitney.cornerOf q x) Q₂
  rw [Whitney.torusMaxDist_comm Q₁ (Whitney.cornerOf q x)] at htri
  omega

theorem partStep4Chi_sum_sq (hq : 0 < q) (hL : q ∣ L)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (x : Sites .d2 L) :
    ∑ j : Option A', (partStep4Chi q A' j x) ^ 2 = 1 := by
  rw [Fintype.sum_option]
  by_cases hex : ∃ Q : A', chiHatQ q Q.1 x ≠ 0
  · obtain ⟨Q₀, hQ₀⟩ := hex
    have hother : ∀ Q ∈ A', Q ≠ Q₀.1 → chiHatQ q Q x = 0 := fun Q hQ hne => by
      by_contra hnz
      exact hne (partStep4Chi_at_most_one hq hL hA' hsep x hQ Q₀.2 hnz hQ₀)
    have hsum_some : ∑ Q : A', (partStep4Chi q A' (some Q) x) ^ 2 = chiHatQ q Q₀.1 x ^ 2 := by
      rw [Finset.sum_eq_single Q₀]
      · rfl
      · intro Q _ hne
        simp [partStep4Chi, hother Q.1 Q.2 (fun h => hne (Subtype.ext h))]
      · intro h; exact absurd (Finset.mem_univ Q₀) h
    have hprod_none : partStep4Chi q A' none x = chiHatQCompl q Q₀.1 x := by
      change (∏ Q ∈ A', chiHatQCompl q Q x) = chiHatQCompl q Q₀.1 x
      rw [Finset.prod_eq_single Q₀.1]
      · intro Q hQ hne; exact chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hother Q hQ hne)
      · intro h; exact absurd Q₀.2 h
    rw [hsum_some, hprod_none, add_comm]
    exact chiHatQ_sq_add_compl_sq q Q₀.1 x
  · push Not at hex
    have hsum_some : ∑ Q : A', (partStep4Chi q A' (some Q) x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun Q _ => by simp [partStep4Chi, hex Q]
    have hprod_none : partStep4Chi q A' none x = 1 :=
      Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hex ⟨Q, hQ⟩)
    rw [hsum_some, hprod_none]; norm_num

lemma abs_chiHatQ_sub_le_dist (hq : 0 < q) (Q : Sites .d2 L) {x y : Sites .d2 L} {t : ℕ}
    (hxy : torusMaxDist x y ≤ t) :
    |chiHatQ q Q x - chiHatQ q Q y| ≤ 2 * (t : ℝ) / (q : ℝ) ∧
    |chiHatQCompl q Q x - chiHatQCompl q Q y| ≤ 3 * (t : ℝ) / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd : |(Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
      (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)| ≤ (t : ℝ) :=
    (Whitney.abs_torusDist_sub_le (enlarged .d2 L q Q) x y).trans (by exact_mod_cast hxy)
  have hparam : |chiHatParam q Q x - chiHatParam q Q y| ≤ 4 * (t : ℝ) / (3 * (q : ℝ)) := by
    unfold chiHatParam
    calc |min 1 ((4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ))) -
          min 1 ((4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ)))|
        ≤ |(4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)) -
            (4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ))| :=
          abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
      _ = (4 / (3 * (q : ℝ))) * |(Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
            (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)| := by
          rw [show (4 * (Whitney.torusDist (enlarged .d2 L q Q) x : ℝ)) / (3 * (q : ℝ)) -
              (4 * (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) / (3 * (q : ℝ)) =
              (4 / (3 * (q : ℝ))) * ((Whitney.torusDist (enlarged .d2 L q Q) x : ℝ) -
                (Whitney.torusDist (enlarged .d2 L q Q) y : ℝ)) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 4 * (t : ℝ) / (3 * (q : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 4 / (3 * (q : ℝ)))
          linarith [show 4 / (3 * (q : ℝ)) * (t : ℝ) = 4 * (t : ℝ) / (3 * (q : ℝ)) by ring]
  constructor
  · calc |chiHatQ q Q x - chiHatQ q Q y|
        ≤ (3 / 2 : ℝ) * |chiHatParam q Q x - chiHatParam q Q y| :=
          abs_cos_chiHatProfile_sub_le (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
            (chiHatParam_mem_Icc q Q y).1 (chiHatParam_mem_Icc q Q y).2
      _ ≤ (3 / 2 : ℝ) * (4 * (t : ℝ) / (3 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hparam (by positivity)
      _ = 2 * (t : ℝ) / (q : ℝ) := by field_simp [hq0.ne']; ring
  · calc |chiHatQCompl q Q x - chiHatQCompl q Q y|
        ≤ |chiHatAngle q Q x - chiHatAngle q Q y| := Real.abs_sin_sub_sin_le _ _
      _ ≤ 2 * |chiHatParam q Q x - chiHatParam q Q y| :=
          abs_chiHatProfile_sub_le (chiHatParam_mem_Icc q Q x).1 (chiHatParam_mem_Icc q Q x).2
            (chiHatParam_mem_Icc q Q y).1 (chiHatParam_mem_Icc q Q y).2
      _ ≤ 2 * (4 * (t : ℝ) / (3 * (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hparam (by positivity)
      _ ≤ 3 * (t : ℝ) / (q : ℝ) := by
          have h1 : 2 * (4 * (t : ℝ) / (3 * (q : ℝ))) = (8 / 3 : ℝ) * ((t : ℝ) / (q : ℝ)) := by ring
          have h2 : 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) := by ring
          have hnn : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
          linarith

/-- On adjacent sites with `7 * q`-separated `A'`, `partStep4Chi q A' none` is `3 / q`-Lipschitz! -/
theorem partStep4Chi_none_lipschitz (D : Grid .d2 L q)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂)
    {x y : Sites .d2 L} (hadj : (torusGraph 2 L).Adj x y) :
    |partStep4Chi q A' none x - partStep4Chi q A' none y| ≤ 3 / (q : ℝ) := by
  have hsep5 : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂ :=
    fun Q₁ h1 Q₂ h2 hne => le_trans (by omega) (hsep Q₁ h1 Q₂ h2 hne)
  have hxy1 : torusMaxDist x y ≤ 1 := (Whitney.torusMaxDist_of_adj hadj).le
  have hprod_eq : ∀ z : Sites .d2 L, ∀ Q₀ ∈ A', chiHatQ q Q₀ z ≠ 0 →
      partStep4Chi q A' none z = chiHatQCompl q Q₀ z := fun z Q₀ hQ₀ hnz => by
    change (∏ Q ∈ A', chiHatQCompl q Q z) = chiHatQCompl q Q₀ z
    rw [Finset.prod_eq_single Q₀]
    · intro Q hQ hne
      exact chiHatQCompl_eq_one_of_chiHatQ_eq_zero (by
        by_contra h; exact hne (partStep4Chi_at_most_one D.positive D.divides hA' hsep5 z hQ hQ₀ h hnz))
    · intro h; exact absurd hQ₀ h
  by_cases hx : ∃ Q₁ ∈ A', chiHatQ q Q₁ x ≠ 0
  · obtain ⟨Q₁, hQ₁, hnz1⟩ := hx
    have hpx := hprod_eq x Q₁ hQ₁ hnz1
    by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
    · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
      have hQeq : Q₁ = Q₂ := by
        by_contra hne
        have hq_pos := D.positive
        have hd1 := chiHatQ_ne_zero_corner_dist D.positive D.divides (hA' hQ₁) hnz1
        have hd2 := chiHatQ_ne_zero_corner_dist D.positive D.divides (hA' hQ₂) hnz2
        have hxy_c : torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q y) ≤ 1 * q :=
          WeakExchange.Exterior.corners_near D (k := 1) (by simpa using hxy1.trans D.positive)
        have h12 := hsep Q₁ hQ₁ Q₂ hQ₂ hne
        have t1 := Whitney.torusMaxDist_triangle Q₁ (Whitney.cornerOf q x) (Whitney.cornerOf q y)
        have t2 := Whitney.torusMaxDist_triangle Q₁ (Whitney.cornerOf q y) Q₂
        rw [Whitney.torusMaxDist_comm Q₁ (Whitney.cornerOf q x)] at t1
        omega
      subst hQeq
      rw [hpx, hprod_eq y Q₁ hQ₁ hnz2]
      exact chiHatQ_compl_lipschitz D.positive Q₁ hadj
    · push Not at hy
      have hpy : partStep4Chi q A' none y = 1 :=
        Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
      rw [hpx, hpy, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q₁ hQ₁)]
      exact chiHatQ_compl_lipschitz D.positive Q₁ hadj
  · push Not at hx
    have hpx : partStep4Chi q A' none x = 1 :=
      Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q hQ)
    by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
    · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
      rw [hpx, hprod_eq y Q₂ hQ₂ hnz2, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q₂ hQ₂)]
      exact chiHatQ_compl_lipschitz D.positive Q₂ hadj
    · push Not at hy
      have hpy : partStep4Chi q A' none y = 1 :=
        Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
      rw [hpx, hpy, sub_self, abs_zero]; positivity

theorem partStep4Chi_grad_sq_le (hq : 0 < q) (hL : q ∣ L)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (x y : Sites .d2 L) {t : ℕ} (hxy : torusMaxDist x y ≤ t) :
    ∑ j : Option A', (partStep4Chi q A' j x - partStep4Chi q A' j y) ^ 2 ≤
      (t : ℝ) ^ 2 * (44 / (q : ℝ) ^ 2) := by
  classical
  have hprod_eq : ∀ z : Sites .d2 L, ∀ Q₀ ∈ A', chiHatQ q Q₀ z ≠ 0 →
      partStep4Chi q A' none z = chiHatQCompl q Q₀ z := fun z Q₀ hQ₀ hnz => by
    change (∏ Q ∈ A', chiHatQCompl q Q z) = chiHatQCompl q Q₀ z
    rw [Finset.prod_eq_single Q₀]
    · intro Q hQ hne
      exact chiHatQCompl_eq_one_of_chiHatQ_eq_zero (by
        by_contra h; exact hne (partStep4Chi_at_most_one hq hL hA' hsep z hQ hQ₀ h hnz))
    · intro h; exact absurd hQ₀ h
  have hnone_abs : |partStep4Chi q A' none x - partStep4Chi q A' none y| ≤ 6 * (t : ℝ) / (q : ℝ) := by
    by_cases hx : ∃ Q₁ ∈ A', chiHatQ q Q₁ x ≠ 0
    · obtain ⟨Q₁, hQ₁, hnz1⟩ := hx
      rw [hprod_eq x Q₁ hQ₁ hnz1]
      by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
      · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
        rw [hprod_eq y Q₂ hQ₂ hnz2]
        by_cases heq : Q₁ = Q₂
        · subst heq
          exact ((abs_chiHatQ_sub_le_dist hq Q₁ hxy).2).trans (by
            have : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
            linarith [show 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) by ring,
              show 6 * (t : ℝ) / (q : ℝ) = 6 * ((t : ℝ) / (q : ℝ)) by ring])
        · have h1y : chiHatQ q Q₁ y = 0 := by
            by_contra h; exact heq (partStep4Chi_at_most_one hq hL hA' hsep y hQ₁ hQ₂ h hnz2)
          have h2x : chiHatQ q Q₂ x = 0 := by
            by_contra h; exact heq (partStep4Chi_at_most_one hq hL hA' hsep x hQ₁ hQ₂ hnz1 h)
          have hc1 : chiHatQCompl q Q₁ y = 1 := chiHatQCompl_eq_one_of_chiHatQ_eq_zero h1y
          have hc2 : chiHatQCompl q Q₂ x = 1 := chiHatQCompl_eq_one_of_chiHatQ_eq_zero h2x
          calc |chiHatQCompl q Q₁ x - chiHatQCompl q Q₂ y|
              ≤ |chiHatQCompl q Q₁ x - 1| + |1 - chiHatQCompl q Q₂ y| := abs_sub_le _ 1 _
            _ = |chiHatQCompl q Q₁ x - chiHatQCompl q Q₁ y| +
                |chiHatQCompl q Q₂ x - chiHatQCompl q Q₂ y| := by rw [hc1, hc2]
            _ ≤ 3 * (t : ℝ) / (q : ℝ) + 3 * (t : ℝ) / (q : ℝ) :=
                add_le_add (abs_chiHatQ_sub_le_dist hq Q₁ hxy).2 (abs_chiHatQ_sub_le_dist hq Q₂ hxy).2
            _ = 6 * (t : ℝ) / (q : ℝ) := by ring
      · push Not at hy
        have hpy : partStep4Chi q A' none y = 1 :=
          Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
        rw [hpy, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q₁ hQ₁)]
        exact ((abs_chiHatQ_sub_le_dist hq Q₁ hxy).2).trans (by
          have : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
          linarith [show 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) by ring,
            show 6 * (t : ℝ) / (q : ℝ) = 6 * ((t : ℝ) / (q : ℝ)) by ring])
    · push Not at hx
      have hpx : partStep4Chi q A' none x = 1 :=
        Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q hQ)
      rw [hpx]
      by_cases hy : ∃ Q₂ ∈ A', chiHatQ q Q₂ y ≠ 0
      · obtain ⟨Q₂, hQ₂, hnz2⟩ := hy
        rw [hprod_eq y Q₂ hQ₂ hnz2, ← chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx Q₂ hQ₂)]
        exact ((abs_chiHatQ_sub_le_dist hq Q₂ hxy).2).trans (by
          have : 0 ≤ (t : ℝ) / (q : ℝ) := by positivity
          linarith [show 3 * (t : ℝ) / (q : ℝ) = 3 * ((t : ℝ) / (q : ℝ)) by ring,
            show 6 * (t : ℝ) / (q : ℝ) = 6 * ((t : ℝ) / (q : ℝ)) by ring])
      · push Not at hy
        have hpy : partStep4Chi q A' none y = 1 :=
          Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy Q hQ)
        rw [hpy, sub_self, abs_zero]; positivity
  have hnone_sq : (partStep4Chi q A' none x - partStep4Chi q A' none y) ^ 2 ≤
      (6 * (t : ℝ) / (q : ℝ)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hnone_abs 2
  let Sx : Finset A' := Finset.univ.filter fun Q => chiHatQ q Q.1 x ≠ 0
  let Sy : Finset A' := Finset.univ.filter fun Q => chiHatQ q Q.1 y ≠ 0
  have hSx_card : Sx.card ≤ 1 := Finset.card_le_one.mpr fun Q₁ h1 Q₂ h2 =>
    Subtype.ext (partStep4Chi_at_most_one hq hL hA' hsep x Q₁.2 Q₂.2
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hSy_card : Sy.card ≤ 1 := Finset.card_le_one.mpr fun Q₁ h1 Q₂ h2 =>
    Subtype.ext (partStep4Chi_at_most_one hq hL hA' hsep y Q₁.2 Q₂.2
      (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hsome_le : ∑ Q : A', (partStep4Chi q A' (some Q) x - partStep4Chi q A' (some Q) y) ^ 2 ≤
      2 * (2 * (t : ℝ) / (q : ℝ)) ^ 2 := by
    calc ∑ Q : A', (partStep4Chi q A' (some Q) x - partStep4Chi q A' (some Q) y) ^ 2
        = ∑ Q ∈ Sx ∪ Sy, (partStep4Chi q A' (some Q) x - partStep4Chi q A' (some Q) y) ^ 2 := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hnot => ?_
          have hx0 : chiHatQ q Q.1 x = 0 := by
            by_contra h; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          have hy0 : chiHatQ q Q.1 y = 0 := by
            by_contra h; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
          simp [partStep4Chi, hx0, hy0]
      _ ≤ ∑ _Q ∈ Sx ∪ Sy, (2 * (t : ℝ) / (q : ℝ)) ^ 2 := Finset.sum_le_sum fun Q _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_chiHatQ_sub_le_dist hq Q.1 hxy).1 2
      _ = ((Sx ∪ Sy).card : ℝ) * (2 * (t : ℝ) / (q : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 * (t : ℝ) / (q : ℝ)) ^ 2 := by
          have hc : ((Sx ∪ Sy).card : ℝ) ≤ 2 := by
            exact_mod_cast ((Finset.card_union_le Sx Sy).trans (by omega))
          exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  rw [Fintype.sum_option]
  have hcalc : (6 * (t : ℝ) / (q : ℝ)) ^ 2 + 2 * (2 * (t : ℝ) / (q : ℝ)) ^ 2 =
      (t : ℝ) ^ 2 * (44 / (q : ℝ) ^ 2) := by ring
  linarith only [hnone_sq, hsome_le, hcalc]

theorem partStep4Chi_const_outside (D : Grid .d2 L q)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    {x y : Sites .d2 L}
    (hx : x ∉ (A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q))
    (hxy : torusMaxDist x y ≤ q) :
    ∀ j : Option A', partStep4Chi q A' j y = partStep4Chi q A' j x := by
  have hzero : ∀ z : Sites .d2 L, torusMaxDist x z ≤ q →
      ∀ Q ∈ A', chiHatQ q Q z = 0 := by
    intro z hxz Q hQ
    by_contra hne
    have hdQ := chiHatQ_ne_zero_corner_dist D.positive D.divides (hA' hQ) hne
    have hcx : Whitney.cornerOf q x ∈ corners .d2 L q := Whitney.cornerOf_mem_corners x
    have hxz_c : torusMaxDist (Whitney.cornerOf q x) (Whitney.cornerOf q z) ≤ 1 * q :=
      WeakExchange.Exterior.corners_near D (k := 1) (by simpa using hxz)
    have hxQ : torusMaxDist (Whitney.cornerOf q x) Q ≤ 3 * q := by
      have ht := Whitney.torusMaxDist_triangle (Whitney.cornerOf q x) (Whitney.cornerOf q z) Q
      omega
    exact hx (Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q x,
      Finset.mem_biUnion.mpr ⟨Q, hQ, (Absorb.mem_neighborhood_iff D.positive D.divides (hA' hQ) hcx).mpr hxQ⟩,
      Whitney.mem_cube_cornerOf D.positive x⟩)
  have hx0 := hzero x (by simp [Whitney.torusMaxDist_self])
  have hy0 := hzero y hxy
  intro j
  cases j with
  | some Q => simp [partStep4Chi, hx0 Q.1 Q.2, hy0 Q.1 Q.2]
  | none =>
    change (∏ Q ∈ A', chiHatQCompl q Q y) = ∏ Q ∈ A', chiHatQCompl q Q x
    rw [Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hy0 Q hQ),
      Finset.prod_eq_one fun Q hQ => chiHatQCompl_eq_one_of_chiHatQ_eq_zero (hx0 Q hQ)]

private lemma scalePair_scalePair_qbar_eq_part (pf : Pair .d2 L)
    (φ χ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hφχ : ∀ x, φ x * χ x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R : ℝ) (Y : Region .d2 L) :
    (Outside.scalePair (Outside.scalePair pf φ hφ) χ hχ).qbar W R Y =
      (Outside.scalePair pf (fun x => φ x * χ x) hφχ).qbar W R Y := by
  have hF : (Outside.scalePair (Outside.scalePair pf φ hφ) χ hχ).F =
      (Outside.scalePair pf (fun x => φ x * χ x) hφχ).F := by
    ext ⟨z, j⟩ k
    rw [Outside.scalePair_F_apply, Outside.scalePair_F_apply, Outside.scalePair_F_apply]
    push_cast; ring
  have hline : ∀ z, (Outside.scalePair (Outside.scalePair pf φ hφ) χ hχ).line z =
      (Outside.scalePair pf (fun x => φ x * χ x) hφχ).line z := fun _ => rfl
  unfold Pair.qbar HubbardFerro.scaleAvg Pair.shifted Pair.bondForm Pair.deltaColumn
  simp_rw [hF, hline]

/-- **Physical Step 4 `D_chiC` localization onto `A'` + remainder `none` on `PartDraw .d2 L p₁ l₁`**. -/
theorem step4_D_chi_split_part_2d {p₁ l₁ : ℕ} [NeZero p₁] (D : Grid .d2 L q) (W : Window)
    (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q) {R : ℝ} (hR : 0 < R)
    {A' : Finset (Sites .d2 L)} (hA' : A' ⊆ corners .d2 L q)
    (hsep : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂)
    (φ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ1 : ∀ Q ∈ A', ∀ x, torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q → φ x = 1)
    (f : CWave .d2 L) :
    let S₃ : Region .d2 L := (A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q);
    let χ_rem : Sites .d2 L → ℝ := partStep4Chi q A' none;
    let hrem : ∀ x, φ x * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨mul_nonneg (hφ x).1 (partStep4Chi_mem_Icc q A' none x).1,
       (mul_le_of_le_one_right (hφ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hφ x).2⟩;
    let s₁ : ℝ := (q : ℝ) / R;
    ((∑ Q ∈ A', D_Q_physC p₁ l₁ q W R f Q) +
        D_chiC p₁ l₁ W R (fun x => φ x * χ_rem x) hrem f -
        (176 / s₁ ^ 2) * occupation .d2 S₃ f ≤
      D_chiC p₁ l₁ W R φ hφ f) ∧
    (Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f ≤
      Absorb.ZCase.weightedKinetic .d2 R φ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f) := by
  intro S₃ χ_rem hrem s₁
  have hq0 : (0 : ℝ) < q := by exact_mod_cast D.positive
  have hB : 0 ≤ (44 : ℝ) / (q : ℝ) ^ 2 := by positivity
  have hcoef : 2 * R ^ 2 * (44 / (q : ℝ) ^ 2) = 88 / s₁ ^ 2 := by
    dsimp only [s₁]; field_simp [hR.ne', hq0.ne']; ring
  let χ := partStep4Chi q A'
  let hχ := partStep4Chi_mem_Icc q A'
  have hsum := partStep4Chi_sum_sq D.positive D.divides hA' hsep
  have hφ_abs : ∀ x, |φ x| ≤ 1 := fun x => abs_le.mpr ⟨by linarith [(hφ x).1], (hφ x).2⟩
  have hφχ_mem : ∀ j : Option A', ∀ x, φ x * χ j x ∈ Set.Icc (0 : ℝ) 1 := fun j x =>
    ⟨mul_nonneg (hφ x).1 (hχ j x).1,
     (mul_le_of_le_one_right (hφ x).1 (hχ j x).2).trans (hφ x).2⟩
  -- 1. Kinetic localization
  have hkin := weightedKinetic_partition_unity_2d R hB S₃ φ hφ_abs χ hsum
    (fun x hx y hadj j =>
      partStep4Chi_const_outside D hA' hx ((Whitney.torusMaxDist_of_adj hadj).le.trans D.positive) j)
    (fun x y hadj => by
      have h1 := partStep4Chi_grad_sq_le D.positive D.divides hA' hsep x y (t := 1)
        (Whitney.torusMaxDist_of_adj hadj).le
      have hsym : ∑ j : Option A', (χ j y - χ j x) ^ 2 = ∑ j : Option A', (χ j x - χ j y) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
      simpa [hsym] using h1)
    f
  rw [hcoef] at hkin
  have hkin_eq_abs : ∀ u : Sites .d2 L → ℝ,
      Outside.weightedKinetic .d2 R u f = Absorb.ZCase.weightedKinetic .d2 R u f := fun _ => rfl
  simp_rw [hkin_eq_abs] at hkin
  have hkin_split :
      (∑ j : Option A', Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * χ j x) f) =
      Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f +
        ∑ Q ∈ A', Absorb.ZCase.weightedKinetic .d2 R (chiHatQ q Q) f := by
    rw [Fintype.sum_option]
    congr 1
    rw [← Finset.sum_coe_sort A' (fun Q => Absorb.ZCase.weightedKinetic .d2 R (chiHatQ q Q) f)]
    refine Finset.sum_congr rfl fun Q _ => ?_
    have hfun : (fun x => φ x * χ (some Q) x) = chiHatQ q Q.1 := funext fun x =>
      mul_chiHatQ_eq D.positive D.divides (hA' Q.2) (hφ1 Q.1 Q.2) x
    rw [hfun]
  have hkin_lo :
      Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f +
        ∑ Q ∈ A', Absorb.ZCase.weightedKinetic .d2 R (chiHatQ q Q) f -
        (88 / s₁ ^ 2) * occupation .d2 S₃ f ≤
      Absorb.ZCase.weightedKinetic .d2 R φ f := by
    rw [← hkin_split]; linarith [(abs_le.mp hkin).2]
  have hkin_rem :
      Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f ≤
      Absorb.ZCase.weightedKinetic .d2 R φ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f := by
    have hsum_nn : 0 ≤ ∑ Q ∈ A', Absorb.ZCase.weightedKinetic .d2 R (chiHatQ q Q) f :=
      Finset.sum_nonneg fun Q _ => Outside.weightedKinetic_nonneg R (chiHatQ q Q) f
    linarith [hkin_lo, hsum_nn]
  -- 2. Integrated `qbar` localization on `PartDraw .d2 L p₁ l₁`
  let Qmean (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : ℝ :=
    partSingleMean2DC p₁ l₁ f fun P₁ ω₁ =>
      (Absorb.scalePair (partRawPair P₁ f ω₁) u hu).qbar W R Finset.univ
  have hqbar_mean :
      Qmean φ hφ - (88 / s₁ ^ 2) * occupation .d2 S₃ f ≤
      Qmean (fun x => φ x * χ_rem x) hrem +
        ∑ Q ∈ A', Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q) := by
    have hpt : ∀ (P₁ : PartDraw .d2 L p₁ l₁) (ω₁ : CellIndex .d2 p₁ → Label (Sites .d2 L)),
        let p₀ := Outside.scalePair (partRawPair P₁ f ω₁) φ hφ
        p₀.qbar W R Finset.univ - (88 / s₁ ^ 2) * p₀.localTrace S₃ ≤
        ∑ j : Option A',
          (Outside.scalePair (partRawPair P₁ f ω₁)
            (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ := by
      intro P₁ ω₁ p₀
      have hq := qbar_partition_unity_2d p₀ W hα0 hα1 R hB S₃ χ hχ hsum
        (fun x hx a t ht j => by
          have hax := WeakExchange.Exterior.axis_dist x a t
          exact ⟨partStep4Chi_const_outside D hA' hx (hax.1.trans (ht.le.trans hst)) j,
            partStep4Chi_const_outside D hA' hx (hax.2.trans (ht.le.trans hst)) j⟩)
        (fun x a t _ _ =>
          partStep4Chi_grad_sq_le D.positive D.divides hA' hsep x _ (WeakExchange.Exterior.axis_dist x a t).1)
      rw [hcoef] at hq
      have hsc : ∀ j : Option A',
          (Outside.scalePair p₀ (χ j) (hχ j)).qbar W R Finset.univ =
          (Outside.scalePair (partRawPair P₁ f ω₁)
            (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ := fun j =>
        scalePair_scalePair_qbar_eq_part _ φ (χ j) hφ (hχ j) (hφχ_mem j) W R Finset.univ
      simp_rw [hsc] at hq
      linarith [(abs_le.mp hq).1]
    have hP_ineq : ∀ P₁ : PartDraw .d2 L p₁ l₁,
        (∫ ω₁, partSpinLabelWeight P₁ f ω₁ *
            (Absorb.scalePair (partRawPair P₁ f ω₁) φ hφ).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) -
        (88 / s₁ ^ 2) * (∫ ω₁, partSpinLabelWeight P₁ f ω₁ *
            (Absorb.scalePair (partRawPair P₁ f ω₁) φ hφ).localTrace S₃
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) ≤
        ∑ j : Option A', ∫ ω₁, partSpinLabelWeight P₁ f ω₁ *
            (Absorb.scalePair (partRawPair P₁ f ω₁)
              (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁) := by
      intro P₁
      have hi_φ := integrable_part_scalePair_rawPair_all P₁ f φ hφ W R 0 Finset.univ
      have hi_tr := (integrable_part_scalePair_rawPair_all P₁ f φ hφ W R 0 S₃).1
      have hi_j : ∀ j : Option A',
          Integrable (fun ω₁ => partSpinLabelWeight P₁ f ω₁ *
            (Absorb.scalePair (partRawPair P₁ f ω₁)
              (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ)
            (allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) := fun j =>
        (integrable_part_scalePair_rawPair_all P₁ f
          (fun x => φ x * χ j x) (hφχ_mem j) W R 0 Finset.univ).2.2.1
      rw [← integral_const_mul, ← integral_sub hi_φ.2.2.1 (hi_tr.const_mul _),
        ← integral_finsetSum Finset.univ (fun j _ => hi_j j)]
      refine integral_mono (hi_φ.2.2.1.sub (hi_tr.const_mul _))
        (integrable_finsetSum Finset.univ fun j _ => hi_j j) fun ω₁ => ?_
      have hw := partSpinLabelWeight_nonneg P₁ f ω₁
      have hm := mul_le_mul_of_nonneg_left (hpt P₁ ω₁) hw
      rw [Finset.mul_sum] at hm
      simp_rw [absorb_scalePair_eq_out]
      linarith
    have hmean := (uniformLaw (PartDraw .d2 L p₁ l₁)).mean_le fun P₁ _ => hP_ineq P₁
    have hlhs : (uniformLaw (PartDraw .d2 L p₁ l₁)).mean (fun P₁ =>
        (∫ ω₁, partSpinLabelWeight P₁ f ω₁ *
            (Absorb.scalePair (partRawPair P₁ f ω₁) φ hφ).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) -
        (88 / s₁ ^ 2) * (∫ ω₁, partSpinLabelWeight P₁ f ω₁ *
            (Absorb.scalePair (partRawPair P₁ f ω₁) φ hφ).localTrace S₃
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁))) =
        Qmean φ hφ - (88 / s₁ ^ 2) * partSingleMean2DC p₁ l₁ f
          (fun P₁ ω₁ => (Absorb.scalePair (partRawPair P₁ f ω₁) φ hφ).localTrace S₃) := by
      unfold Qmean partSingleMean2DC Law.mean
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hrhs : (uniformLaw (PartDraw .d2 L p₁ l₁)).mean (fun P₁ =>
        ∑ j : Option A', ∫ ω₁, partSpinLabelWeight P₁ f ω₁ *
            (Absorb.scalePair (partRawPair P₁ f ω₁)
              (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ
          ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) =
        Qmean (fun x => φ x * χ_rem x) hrem +
          ∑ Q ∈ A', Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q) := by
      have hswap : (uniformLaw (PartDraw .d2 L p₁ l₁)).mean (fun P₁ =>
          ∑ j : Option A', ∫ ω₁, partSpinLabelWeight P₁ f ω₁ *
              (Absorb.scalePair (partRawPair P₁ f ω₁)
                (fun x => φ x * χ j x) (hφχ_mem j)).qbar W R Finset.univ
            ∂allMeasure (Sites .d2 L) (CellIndex .d2 p₁)) =
          ∑ j : Option A', Qmean (fun x => φ x * χ j x) (hφχ_mem j) := by
        unfold Law.mean Qmean partSingleMean2DC
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap, Fintype.sum_option]
      congr 1
      rw [← Finset.sum_coe_sort A' (fun Q => Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q))]
      refine Finset.sum_congr rfl fun Q _ => ?_
      have hfun : (fun x => φ x * χ (some Q) x) = chiHatQ q Q.1 := funext fun x =>
        mul_chiHatQ_eq D.positive D.divides (hA' Q.2) (hφ1 Q.1 Q.2) x
      exact partSingleMean2D_scalePair_qbar_congr f
        (hφχ_mem (some Q)) (chiHatQ_mem_Icc q Q.1) hfun W R Finset.univ
    rw [hlhs, hrhs] at hmean
    have htr_le := partSingleMean2D_scalePair_rawPair_localTrace_le (p := p₁) (l := l₁) S₃ φ hφ f
    have hcoef_nn : 0 ≤ 88 / s₁ ^ 2 := by positivity
    nlinarith [hmean, htr_le, hcoef_nn]
  refine ⟨?_, hkin_rem⟩
  have hD_sum : ∑ Q ∈ A', D_Q_physC p₁ l₁ q W R f Q =
      (∑ Q ∈ A', Absorb.ZCase.weightedKinetic .d2 R (chiHatQ q Q) f) -
      (∑ Q ∈ A', Qmean (chiHatQ q Q) (chiHatQ_mem_Icc q Q)) := by
    unfold D_Q_physC D_chiC Qmean
    rw [Finset.sum_sub_distrib]
    rfl
  have hD_rem : D_chiC p₁ l₁ W R (fun x => φ x * χ_rem x) hrem f =
      Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f -
      Qmean (fun x => φ x * χ_rem x) hrem := rfl
  have hD_phi : D_chiC p₁ l₁ W R φ hφ f =
      Absorb.ZCase.weightedKinetic .d2 R φ f - Qmean φ hφ := rfl
  rw [hD_sum, hD_rem, hD_phi]
  have h176 : (88 / s₁ ^ 2) * occupation .d2 S₃ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f =
      (176 / s₁ ^ 2) * occupation .d2 S₃ f := by ring
  linarith [hkin_lo, hqbar_mean, h176]

/-- **Complete Physical Step 4 Equation `(7.10)` on `PartDraw .d2 L p₁ l₁`**:
extracts a `7 * q`-separated subset `A' ⊆ A` (`1 / 441` weight) and yields `(7.10)` for
`Statements2D.D_chiC` and `Statements2D.D_pos_physC`. -/
theorem step4_excess_gain_part_2d {p₁ l₁ : ℕ} [NeZero p₁] (D : Grid .d2 L q) (hL14 : 14 * q ≤ L)
    (W : Window) (hα0 : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q)
    {R δ' C_n n_φ : ℝ} (hR : 0 < R) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1)
    {A : Finset (Sites .d2 L)} (hA : A ⊆ corners .d2 L q)
    (φ : Sites .d2 L → ℝ) (hφ : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hφ1 : ∀ Q ∈ A, ∀ x, torusMaxDist (Whitney.cornerOf q x) Q ≤ 2 * q → φ x = 1)
    (f : CWave .d2 L)
    (hDrem : ∀ (A' : Finset (Sites .d2 L)), A' ⊆ A →
      (∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂) →
      let χ_rem : Sites .d2 L → ℝ := partStep4Chi q A' none;
      let hrem : ∀ x, φ x * χ_rem x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
        ⟨mul_nonneg (hφ x).1 (partStep4Chi_mem_Icc q A' none x).1,
         (mul_le_of_le_one_right (hφ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hφ x).2⟩;
      (-δ') * (Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * χ_rem x) f + C_n * n_φ) ≤
        D_chiC p₁ l₁ W R (fun x => φ x * χ_rem x) hrem f) :
    let S₃ : Region .d2 L := (A.biUnion (neighborhood .d2 q 3)).biUnion (cube q);
    let s₁ : ℝ := (q : ℝ) / R;
    (1 / 441 : ℝ) * ∑ Q ∈ A, D_pos_physC p₁ l₁ q W R f Q -
      δ' * Absorb.ZCase.weightedKinetic .d2 R φ f -
      (C_n * δ') * n_φ -
      (352 / s₁ ^ 2) * occupation .d2 S₃ f ≤
    D_chiC p₁ l₁ W R φ hφ f := by
  intro S₃ s₁
  obtain ⟨A₀, hA₀_sub, hsep7, hclass⟩ := step4_select_7q_separated_cubes D.positive D.divides
    hL14 A hA (D_pos_physC p₁ l₁ q W R f) (fun Q => D_pos_physC_nonneg p₁ l₁ q W R f Q)
  classical
  let A' : Finset (Sites .d2 L) := A₀.filter fun Q => 0 < D_Q_physC p₁ l₁ q W R f Q
  have hA'_sub_A₀ : A' ⊆ A₀ := Finset.filter_subset _ _
  have hA'_sub_A : A' ⊆ A := hA'_sub_A₀.trans hA₀_sub
  have hA'_sub_c : A' ⊆ corners .d2 L q := hA'_sub_A.trans hA
  have hsep7' : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 7 * q ≤ torusMaxDist Q₁ Q₂ :=
    fun Q₁ h1 Q₂ h2 hne => hsep7 Q₁ (hA'_sub_A₀ h1) Q₂ (hA'_sub_A₀ h2) hne
  have hsep5 : ∀ Q₁ ∈ A', ∀ Q₂ ∈ A', Q₁ ≠ Q₂ → 5 * q ≤ torusMaxDist Q₁ Q₂ :=
    fun Q₁ h1 Q₂ h2 hne => le_trans (by omega) (hsep7' Q₁ h1 Q₂ h2 hne)
  have hsum_A' : ∑ Q ∈ A', D_Q_physC p₁ l₁ q W R f Q = ∑ Q ∈ A₀, D_pos_physC p₁ l₁ q W R f Q := by
    have hrew : ∀ Q ∈ A₀, D_pos_physC p₁ l₁ q W R f Q =
        if 0 < D_Q_physC p₁ l₁ q W R f Q then D_Q_physC p₁ l₁ q W R f Q else 0 := fun Q _ => by
      unfold D_pos_physC
      by_cases hpos : 0 < D_Q_physC p₁ l₁ q W R f Q
      · simp [hpos, max_eq_right hpos.le]
      · simp [hpos, max_eq_left (le_of_not_gt hpos)]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
  have hsplit := step4_D_chi_split_part_2d (p₁ := p₁) (l₁ := l₁) D W hα0 hα1 hst hR hA'_sub_c hsep5 φ hφ
    (fun Q hQ => hφ1 Q (hA'_sub_A hQ)) f
  have hS₃_sub : (A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q) ⊆ S₃ := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨b, hb, hxb⟩
    rcases Finset.mem_biUnion.mp hb with ⟨Q, hQ, hbQ⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_biUnion.mpr ⟨Q, hA'_sub_A hQ, hbQ⟩, hxb⟩
  have hocc_le : occupation .d2 ((A'.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) f ≤
      occupation .d2 S₃ f := by
    unfold occupation
    refine Finset.sum_le_sum fun η _ =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.inter_subset_inter_left hS₃_sub))) (sq_nonneg _)
  have hocc_nn : 0 ≤ occupation .d2 S₃ f := by
    unfold occupation; exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  let hrem_A' : ∀ x, φ x * partStep4Chi q A' none x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (hφ x).1 (partStep4Chi_mem_Icc q A' none x).1,
     (mul_le_of_le_one_right (hφ x).1 (partStep4Chi_mem_Icc q A' none x).2).trans (hφ x).2⟩
  have hsplit1 : (∑ Q ∈ A', D_Q_physC p₁ l₁ q W R f Q) +
      D_chiC p₁ l₁ W R (fun x => φ x * partStep4Chi q A' none x) hrem_A' f -
      (176 / s₁ ^ 2) * occupation .d2 S₃ f ≤ D_chiC p₁ l₁ W R φ hφ f := by
    have hm := mul_le_mul_of_nonneg_left hocc_le (show 0 ≤ 176 / s₁ ^ 2 by positivity)
    linarith [hsplit.1, hm]
  have hsplit2 : Absorb.ZCase.weightedKinetic .d2 R (fun x => φ x * partStep4Chi q A' none x) f ≤
      Absorb.ZCase.weightedKinetic .d2 R φ f + (176 / s₁ ^ 2) * occupation .d2 S₃ f := by
    have hm := mul_le_mul_of_nonneg_left hocc_le (show 0 ≤ 88 / s₁ ^ 2 by positivity)
    have hnn : 0 ≤ (88 / s₁ ^ 2) * occupation .d2 S₃ f := mul_nonneg (by positivity) hocc_nn
    have h176 : (88 / s₁ ^ 2) * occupation .d2 S₃ f + (88 / s₁ ^ 2) * occupation .d2 S₃ f =
        (176 / s₁ ^ 2) * occupation .d2 S₃ f := by ring
    linarith [hsplit.2, hm, hnn, h176]
  have hgain := Reduction2D.step4_excess_gain_D hδ'0 hδ'1
    (show 0 ≤ 176 / s₁ ^ 2 by positivity) hocc_nn
    (hsum_A' ▸ hclass) hsplit1 (hDrem A' hA'_sub_A hsep7') hsplit2
  have h352 : 2 * (176 / s₁ ^ 2) = 352 / s₁ ^ 2 := by ring
  rwa [h352] at hgain

end PhysicalChiHatStep4

end SquareTJ.PlanarZ
