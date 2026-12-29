-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarKernel
public import FixedU.PlanarMaster
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]

set_option maxHeartbeats 2900000 in
/-- Each component carries the exchange and volume terms with its own squared norm. -/
theorem component_energy {q p' l' : ℕ} [NeZero p']
    (hEven : IsEvenTorusSize L) (hL4 : 4 ≤ L) (D : Grid .d2 L q) (hp' : CellParams L p' l')
    (h2l' : 2 * l' ≤ q) (hL_big : 100 * l' + 6 < L)
    (W : Window) {τ R μ m δ' : ℝ} (hτ : 0 < τ) (hR : 0 < R) (hδ' : 0 < δ')
    (ψ : CWave .d2 L) :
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
        vol .d2 R (Finset.univ : Region .d2 L) * nsq ψ := by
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
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
        singlets .d2 Finset.univ ψ) / R ^ 2 +
      (step1ExConst2D * (τ + 1 / (l' : ℝ) + (l' : ℝ) / (q : ℝ)) + 8 / (L : ℝ)) *
        vol .d2 R (Finset.univ : Region .d2 L) * nsq ψ := by
    have h := partSingleMean2D_univ_exchange_step1 hEven D hp' h2l' h4l' hτ.le hR ψ
    exact h
  have hsurf_eq : surfaceEnergy .d2 R (R ^ 2 * m) Finset.univ ψ =
      R ^ 2 * kinetic .d2 Finset.univ ψ +
      (exchangeDensity 2 * ((Finset.univ : Region .d2 L).card : ℝ) * nsq ψ -
        singlets .d2 Finset.univ ψ) / R ^ 2 -
      (R ^ 2 * m) * occupation .d2 Finset.univ ψ := by
    rw [surfaceEnergy_univ_eq_localGrand hL4]
    unfold localGrand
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


end PlanarCost

end ExactHubbard.Coherent
