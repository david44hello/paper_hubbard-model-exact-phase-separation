-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarLayerDefs
import all FixedU.PlanarSplit
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface


namespace PlanarCost

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Leaf2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D SquareTJ.OutsideCut2D SquareTJ.PartitionQbar2D
open SquareTJ.PartitionKinetic2D SquareTJ.CubeColoring2D SquareTJ.Reduction2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open SquareTJ.PlanarZ
variable {L q : ℕ} [NeZero L]
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

set_option maxHeartbeats 5500000 in
/-- The one-body reduction of one unnormalized complex wave. Both cutoffs,
the common set of high kinetic energy cubes and the eligible set are supplied
before applying this estimate to the components of the register. -/
theorem component_layer {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (hL3 : 3 ≤ L) (hq : 2 ≤ q) (D : WeakExchange.Grid .d2 L q)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (W : Window) {R m μ δ τ N : ℝ}
    (hα_lo : alphaMin2D ≤ W.α) (hα_hi : W.α ≤ 1)
    (hR : 0 < R) (hR_le_q : R ≤ (q:ℝ))
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1/2) (hτ0 : 0 < τ)
    (h8l : 8*l ≤ q) (h2l₁ : 2*l₁ ≤ q)
    (hWstop_q : W.stop ≤ q) (hL14q : 14*q ≤ L)
    (hL_small : 100*l+6 < L) (hL_large : 100*l₁+6 < L)
    (hslope_diff : |m - R^2*μ| ≤ δ/100)
    (hμ_bd : |R ^ 2 * μ| ≤ kappaConst .d2 + 1)
    (hsec8_stop : (728 ^ 3 / (δ / 100) ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ)) ≤ 1)
    (htrunc_small : 8 * (1 + 1 / (δ / 100)) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2) ≤ δ / 100)
    (hchem_loss : (kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) ≤ δ / 100)
    (h31 : Tests L p l q W R (δ/100)) (h31' : Tests L p₁ l₁ q W R (δ/100))
    (O_r Ur B S₂_reg A_ex : Region .d2 L) (g : CWave .d2 L) (hg : occupation .d2 B g = 0)
    (hN : 0 ≤ N) (hA_cor : A_ex ⊆ corners .d2 L q) :
    let π_I := Exterior.law hq p l O_r
    let ψ_r := Absorb.psiHot q Ur
    let ψt_r := Absorb.psiTildeHot q Ur
    let ϕ := fun x => Outside.extProfile π_I x * ψ_r x
    let s₁ := (q:ℝ)/R
    let A_supp := Finset.univ.filter fun x => ϕ x ≠ 0
    (∀ x, ψt_r x ≠ 0 → Outside.extProfile π_I x = 1) →
    HeatSupport π_I W q Ur S₂_reg →
    (∀ Q ∈ A_ex, ∀ x, torusMaxDist (Whitney.cornerOf q x) Q ≤ 2*q → ϕ x = 1) →
    occupation .d2 S₂_reg g ≤ s₁^2*N →
    occupation .d2 (thicken .d2 R A_supp) g ≤ s₁^2*N →
    occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g ≤ s₁^2*N →
    π_I.mean (twoVolume p p₁ l l₁ R τ Bᶜ g) - step1ExConst2D * (2*δ) * s₁^2 * N -
      step1ExConst2D * N - (8*(L:ℝ)/R^2)*nsq g ≤
      π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ) / R^2 * nsq g -
        singlets .d2 (Iᶜ ∩ Bᶜ) g / R^2) →
    π_I.mean (twoPrice p p₁ l l₁ q W R μ δ τ Bᶜ Ur g) +
      Outside.weightedKinetic .d2 R ψt_r g - m * Outside.weightedOccupation ψt_r g +
      ((1/441:ℝ)/4) * ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q ≤
      π_I.mean (fun I => Flex.activeExterior .d2 R m Iᶜ Bᶜ g) +
      reductionCost δ s₁ * N + (8*(L:ℝ)/R^2)*nsq g := by
  intro π_I ψ_r ψt_r ϕ s₁ A_supp hsup hprofile hcore hoccS hthick hS3 hstep1_mean
  let hψ_r := Absorb.psiHot_mem_Icc q Ur
  let Z := Bᶜ
  let M_occ : ℝ := 1
  have hM_occ_pos : 0 < M_occ := one_pos
  have hocc_S₂ : occupation .d2 S₂_reg g ≤ M_occ * s₁^2*N := by rw [one_mul]; exact hoccS
  have h3 : occupation .d2 A_supp g ≤ s₁^2*N := by
    refine le_trans ?_ hthick
    unfold occupation
    refine Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left (Crude.self_subset_thicken hR.le A_supp)))
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr D.positive
  have hs₁_pos : 0 < s₁ := div_pos hq0 hR
  have hs₁_ge1 : 1 ≤ s₁ := (one_le_div hR).mpr hR_le_q
  have hs₁R : s₁ * R = (q : ℝ) := div_mul_cancel₀ _ hR.ne'
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hα_pos : 0 < W.α := by have : (0.466 : ℝ) ≤ W.α := hα_lo; linarith
  let δ' : ℝ := δ / 100
  have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
  have hδ'1 : δ' ≤ 1 := by dsimp only [δ']; linarith
  let φ_C := g
  have hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨mul_nonneg (Outside.extProfile_nonneg π_I x) (hψ_r x).1,
     (mul_le_of_le_one_right (Outside.extProfile_nonneg π_I x) (hψ_r x).2).trans
       (Outside.extProfile_le_one π_I x)⟩
  obtain ⟨_, hφ_lip, _, hφ_lap⟩ := WeakExchange.Quartic.section8_profile (d := .d2) hL3 hq p l O_r
  have hwo_ϕ_le : Absorb.ZCase.weightedOccupation ϕ g ≤ M_occ * s₁^2*N := by
    rw [one_mul]
    exact (Outside.weightedOccupation_le_occupation_of_supp ϕ
      (fun x => by rw [abs_of_nonneg (hϕ x).1]; exact (hϕ x).2) A_supp
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x,hx⟩) g).trans h3
  have hth_ϕ_le : s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R A_supp) g ≤ M_occ * s₁^2*N := by
    rw [one_mul]
    exact (mul_le_of_le_one_left (Crude.occupation_nonneg .d2 _ _)
      (pow_le_one₀ (inv_nonneg.mpr hs₁_pos.le) (inv_le_one_of_one_le₀ hs₁_ge1) (n := 2))).trans hthick
  have h31_small := fun χ hχ h => h31 χ hχ h g
  have h31_large := fun χ hχ h => h31' χ hχ h g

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
    (Absorb.scalePair (pairAt τ Z φ_C o) ψ_r hψ_r).qbar W R Iᶜ))
  let q_E : ℝ := π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (pairAt τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ))
  let n_E : ℝ := π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (pairAt τ Z φ_C o) ψ_r hψ_r).localTrace Iᶜ))
  let A_vol : ℝ := π_I.mean (fun I => noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    exchangeDensity 2 * (((selected τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2))
  let loss_ϕ : ℝ := noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeRawPair φ_C o) ϕ hϕ).localTrace (selected τ Z o)ᶜ)
  have hX_eq : π_I.mean (twoPrice p p₁ l l₁ q W R μ δ τ Z Ur g) =
      (1 - δ) * (H - (R ^ 2 * μ) * n_E + A_vol) + (δ / 4) * q_E := by
    have hper_I : ∀ I : Region .d2 L,
        twoPrice p p₁ l l₁ q W R μ δ τ Z Ur g I =
        (1 - δ) * (noReadLabelMean2DC p p₁ l l₁ g (fun o =>
            (Absorb.scalePair (pairAt τ Z φ_C o) ψ_r hψ_r).qbar W R Iᶜ) -
          (R ^ 2 * μ) * noReadLabelMean2DC p p₁ l l₁ g (fun o =>
            (Absorb.scalePair (pairAt τ Z φ_C o) ψ_r hψ_r).localTrace Iᶜ) +
          noReadLabelMean2DC p p₁ l l₁ g (fun o =>
            exchangeDensity 2 * (((selected τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2)) +
        (δ / 4) * noReadLabelMean2DC p p₁ l l₁ g (fun o =>
          (Absorb.scalePair (pairAt τ Z φ_C o) ψ_r hψ_r).q W R Iᶜ) := by
      intro I
      simp only [twoPrice,reducedPrice]
      have hsingle : ∀ (p' l' : ℕ) [NeZero p'],
          partSingleMean2DC p' l' g (fun P ω =>
            (1 - δ) * (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) =
          (1 - δ) * (partSingleMean2DC p' l' g (fun P ω =>
              (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) -
            (R ^ 2 * μ) * partSingleMean2DC p' l' g (fun P ω =>
              (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
            partSingleMean2DC p' l' g (fun P ω =>
              exchangeDensity 2 * (((mask τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2)) +
          (δ / 4) * partSingleMean2DC p' l' g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) := by
        intro p' l' _
        have hi := fun (P : PartDraw .d2 L p' l') =>
          masked_integrable τ P Z φ_C ψ_r hψ_r W R μ Iᶜ
        have hi_ex : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            (exchangeDensity 2 * (((mask τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
          integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
            partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * ((Ω₀ ∩ Z ∩ Iᶜ).card : ℝ) / R ^ 2))
            fun Ω₀ => ((integral_partSpinLabelWeight P φ_C).1).mul_const _
        have hrew : (fun (P : PartDraw .d2 L p' l') ω =>
            (1 - δ) * (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).excess W R μ Iᶜ +
            (δ / 4) * (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) =
            fun P ω =>
              (1 - δ) * ((Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ -
                (R ^ 2 * μ) * (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ +
                exchangeDensity 2 * (((mask τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2) +
              (δ / 4) * (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ := by
          funext P ω
          unfold Pair.excess
          have hΩ : (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).Ω =
              mask τ P Z ω := by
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
      unfold noReadLabelMean2DC pairAt selected
      dsimp only
      erw [hsingle p l, hsingle p₁ l₁]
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
    rw [funext hper_I]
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
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).q W R Iᶜ) ≤
        partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) := by
      intro p' l' _
      rw [← partSingleMean2D_scale]
      exact partSingleMean2D_mono g _ _
        (fun P => (((masked_integrable τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.1).const_mul _).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring))
        (fun P => (masked_integrable τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1)
        (fun P ω => ((Absorb.scalePair _ ψ_r hψ_r).qbar_bounds W R Iᶜ).1)
    unfold noReadLabelMean2DC pairAt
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
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) +
        partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ) =
        Absorb.ZCase.weightedOccupation ϕ g := by
      intro p' l' _
      rw [partSingleMean2D_comm_lawMean π_I g _
        (fun I P => (masked_integrable τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).1)]
      have hi1 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have heq : (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) =
            fun ω => ∑ I : Region .d2 L, π_I.weight I *
              (partSpinLabelWeight P φ_C ω *
                (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) := by
          funext ω; unfold Law.mean; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun I _ =>
          ((masked_integrable τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).1).const_mul _
      have hi2 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ)
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
          partSpinLabelWeight P φ_C ω * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (Ω₀ ∩ Z)ᶜ)
          fun Ω₀ => (integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ (Ω₀ ∩ Z)ᶜ).1
      rw [← partSingleMean2D_add g _ _ hi1 hi2]
      have hpt : ∀ (P : PartDraw .d2 L p' l') (ω : CellIndex .d2 p' → Label (Sites .d2 L)),
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ =
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ := by
        intro P ω
        let Ω := mask τ P Z ω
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
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ) +
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ) =
          fun P ω => (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace Finset.univ := by
        funext P ω; exact hpt P ω
      rw [hfun]
      exact partSingleMean2D_scalePair_rawPair_localTrace_univ ϕ hϕ g
    have hn_eq : n_E = (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p l g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) +
        (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p₁ l₁ g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).localTrace Iᶜ)) := by
      unfold n_E noReadLabelMean2DC pairAt Law.mean
      dsimp only
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    rw [hn_eq]
    unfold loss_ϕ noReadLabelMean2DC outcomeRawPair selected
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
  have hn_E_le : n_E ≤ M_occ * s₁ ^ 2 * N := by
    linarith [htr_split, hloss_nn, hwo_ϕ_le]
  -- Zero-Lipschitz-error `loss_ϕ` bound from `partSingleMean2D_weighted_traceLoss_le`
  have hloss_le : loss_ϕ ≤
      (partLossConst / τ ^ 2) * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) *
        Absorb.ZCase.weightedKinetic .d2 R ϕ g := by
    have h1 := weighted_loss D hg hp (by omega) hL_small hτ0 hR ϕ hϕ
    have h2 := weighted_loss D hg hp₁ h2l₁ hL_large hτ0 hR ϕ hϕ
    unfold lossRate at h1 h2
    have hk_nn : 0 ≤ Absorb.ZCase.weightedKinetic .d2 R ϕ g := Outside.weightedKinetic_nonneg R ϕ g
    have hcoeff_nn : 0 ≤ partLossConst / τ ^ 2 := by unfold partLossConst; have := Loops.loopConst_pos 2; positivity
    unfold loss_ϕ noReadLabelMean2DC outcomeRawPair selected
    dsimp only [φ_C]
    have hsum_le : (1 / 2 : ℝ) * (partLossConst / τ ^ 2 * ((l : ℝ) / R) ^ 2 * Absorb.ZCase.weightedKinetic .d2 R ϕ g) +
        (1 / 2 : ℝ) * (partLossConst / τ ^ 2 * ((l₁ : ℝ) / R) ^ 2 * Absorb.ZCase.weightedKinetic .d2 R ϕ g) ≤
        partLossConst / τ ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) * Absorb.ZCase.weightedKinetic .d2 R ϕ g := by
      have hpos : 0 ≤ partLossConst / τ ^ 2 * (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) *
          Absorb.ZCase.weightedKinetic .d2 R ϕ g :=
        mul_nonneg (mul_nonneg hcoeff_nn (add_nonneg (sq_nonneg _) (sq_nonneg _))) hk_nn
      linarith only [hpos]
    linarith only [h1, h2, hsum_le]
  -- Step 2 many-body kinetic cutoff + absorbing `(R² m) * loss_ϕ`
  let K_phi := Absorb.ZCase.weightedKinetic .d2 R ϕ g
  let K_tilde := Absorb.ZCase.weightedKinetic .d2 R ψt_r g
  have hK_phi_nn : 0 ≤ K_phi := Outside.weightedKinetic_nonneg R ϕ g
  let C_kin_S2 : ℝ := (1800 / 2 + 2 * 1800 ^ 2 + 4 * 4 ^ 2) * M_occ
  have h2_kin :
      (1 - 3 * δ') * K_phi + K_tilde - C_kin_S2 * N ≤
      π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (m) * loss_ϕ := by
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
        C_kin_S2 * N := by
      calc ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) * occupation .d2 S₂_reg g
          ≤ ((1800 / 2 + 2 * 1800 ^ 2 + 2 * 2 * 4 ^ 2) / s₁ ^ 2) *
              (M_occ * s₁ ^ 2 * N) :=
            mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
        _ = C_kin_S2 * N := by
            dsimp only [C_kin_S2]; field_simp [hs₁_pos.ne']; ring
    have hm_abs : |m| ≤ kappaConst .d2 + 2 := by
      have h1 := abs_sub_abs_le_abs_sub (m) (R ^ 2 * μ)
      linarith [hslope_diff, hμ_bd, hδ'1]
    have hmloss : (m) * loss_ϕ ≤ δ' * K_phi := by
      have h1 : (m) * loss_ϕ ≤ (kappaConst .d2 + 2) * loss_ϕ :=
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
    linear_combination hk0' + hS₂_err + hmloss
  -- Step 2 `(7.8)` + Step 3c truncation + Step 3 halves `(7.9)`
  let D_phi := D_chiC p₁ l₁ W R ϕ hϕ g
  let Q_star_raw := noReadLabelMean2DC p p₁ l l₁ g (fun o =>
    (Absorb.scalePair (outcomeRawPair φ_C o) ϕ hϕ).qbar W R Finset.univ)
  let C_qbar_S2 : ℝ := 901 * M_occ
  have hstep3_comb :
      (1 - 6 * δ') * H + (1 / 2 : ℝ) * D_phi -
        (2 * M_occ) * δ * (s₁ ^ 2 * N) -
        C_qbar_S2 * N ≤
      (1 + 3 * δ') * K_phi := by
    -- 2a: `qbar_exterior_section8_2d` averaged over `PartDraw` & `50/50`
    have hq_ext_single : ∀ (p' l' : ℕ) [NeZero p'],
        π_I.mean (fun I => partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) -
        C_qbar_S2 * N ≤
        (1 + δ' / (2 * W.α)) * partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) := by
      intro p' l' _
      rw [partSingleMean2D_comm_lawMean π_I g _
        (fun I P => (masked_integrable τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1)]
      have hcoef_le : 900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ)) ≤
          901 / s₁ ^ 2 := by
        have h1 : ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ)) =
            ((728 ^ 3 / δ' ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ))) / s₁ ^ 2 := by ring
        rw [h1]
        have h2 := div_le_div_of_nonneg_right hsec8_stop (sq_nonneg s₁)
        linarith [show 900 / s₁ ^ 2 + 1 / s₁ ^ 2 = 901 / s₁ ^ 2 by ring]
      have hpt : ∀ (P : PartDraw .d2 L p' l') (ω : CellIndex .d2 p' → Label (Sites .d2 L)),
          π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) ≤
          (1 + δ' / (2 * W.α)) *
            (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ +
          (901 / s₁ ^ 2) * (partRawPair P φ_C ω).localTrace S₂_reg := by
        intro P ω
        have hq8 := OutsideCut2D.qbar_exterior_section8_2d (q := q) (m := p) (l := l) hL3 hq O_r
          (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r W hα_pos hR hδ'0 S₂_reg
          (fun x hx a t ht => (hprofile x hx).2 a t ht)
        have htr_le : (partTruncPair P (mask τ P Z ω) φ_C ω).localTrace S₂_reg ≤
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
              (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) -
            (900 / s₁ ^ 2 + ((728 ^ 3 / δ' ^ 2 + 728) / s₁ ^ 2) * ((W.stop : ℝ) / (q : ℝ))) *
              (partTruncPair P (mask τ P Z ω) φ_C ω).localTrace S₂_reg ≤
            (1 + δ' / (2 * W.α)) *
              (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ := hq8
        have htr_nn := (pair_localTrace_nonneg_le_2d (partTruncPair P (mask τ P Z ω) φ_C ω) S₂_reg).1
        have h1 := mul_le_mul_of_nonneg_right hcoef_le htr_nn
        have h2 := mul_le_mul_of_nonneg_left htr_le (show 0 ≤ 901 / s₁ ^ 2 by positivity)
        linarith only [hq8', h1, h2]
      have hi_lhs : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P => by
        have heq : (fun ω => partSpinLabelWeight P φ_C ω *
            π_I.mean (fun I => (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) =
            fun ω => ∑ I : Region .d2 L, π_I.weight I *
              (partSpinLabelWeight P φ_C ω *
                (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ) := by
          funext ω; unfold Law.mean; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        exact integrable_finsetSum _ fun I _ =>
          ((masked_integrable τ P Z φ_C ψ_r hψ_r W R μ Iᶜ).2.2.1).const_mul _
      have hi_rhs1 : ∀ P : PartDraw .d2 L p' l',
          Integrable (fun ω => partSpinLabelWeight P φ_C ω *
            ((1 + δ' / (2 * W.α)) * (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ))
            (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        (((masked_integrable τ P Z φ_C ϕ hϕ W R μ Finset.univ).2.2.1).const_mul (1 + δ' / (2 * W.α))).congr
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
      have hS2_le : (901 / s₁ ^ 2) * occupation .d2 S₂_reg g ≤ C_qbar_S2 * N := by
        calc (901 / s₁ ^ 2) * occupation .d2 S₂_reg g
            ≤ (901 / s₁ ^ 2) * (M_occ * s₁ ^ 2 * N) :=
              mul_le_mul_of_nonneg_left hocc_S₂ (by positivity)
          _ = C_qbar_S2 * N := by dsimp only [C_qbar_S2]; field_simp [hs₁_pos.ne']
      linarith only [hm, hS2_le]
    -- 2b: Step 3c truncation on each cell size
    have htrunc_single : ∀ (p' l' : ℕ) [NeZero p'],
        partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) ≤
        (1 + δ') * partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
        8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2DC p' l' g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ) := by
      intro p' l' _
      have hi1 : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          ((1 + δ') * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        (((integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ Finset.univ).2.2.1).const_mul (1 + δ')).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only; ring)
      have hi2 : ∀ P : PartDraw .d2 L p' l', Integrable (fun ω => partSpinLabelWeight P φ_C ω *
          (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 *
            (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ))
          (allMeasure (Sites .d2 L) (CellIndex .d2 p')) := fun P =>
        ((integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
          partSpinLabelWeight P φ_C ω * (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (Ω₀ ∩ Z)ᶜ)
          fun Ω₀ => (integrable_part_scalePair_rawPair_all P φ_C ϕ hϕ W R μ (Ω₀ ∩ Z)ᶜ).1).const_mul
            (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [mask]; ring)
      have hm := partSingleMean2D_mono g _ _
        (fun P => (masked_integrable τ P Z φ_C ϕ hϕ W R μ Finset.univ).2.2.1)
        (fun P => ((hi1 P).add (hi2 P)).congr
          (Filter.Eventually.of_forall fun ω => by dsimp only [Pi.add_apply]; ring))
        (fun P ω => qbar_scalePair_partTruncPair_le_partRawPair_2d W R hδ'0 P _ φ_C ω ϕ hϕ)
      rwa [partSingleMean2D_add g _ _ hi1 hi2, partSingleMean2D_scale, partSingleMean2D_scale] at hm
    -- Combine 2a + 2b on the 50/50 mixture
    have hH_split : H = (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p l g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) +
        (1 / 2 : ℝ) * π_I.mean (fun I => partSingleMean2DC p₁ l₁ g (fun P ω =>
          (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ψ_r hψ_r).qbar W R Iᶜ)) := by
      unfold H noReadLabelMean2DC pairAt Law.mean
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
    have hH_le_raw : H - C_qbar_S2 * N ≤
        (1 + δ' / (2 * W.α)) * ((1 + δ') * Q_star_raw + δ' * K_phi) := by
      have h1 := hq_ext_single p l
      have h2 := hq_ext_single p₁ l₁
      have ht1 := htrunc_single p l
      have ht2 := htrunc_single p₁ l₁
      have hfac : 0 ≤ 1 + δ' / (2 * W.α) := by positivity
      have htr_avg : (1 / 2 : ℝ) * partSingleMean2DC p l g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) +
          (1 / 2 : ℝ) * partSingleMean2DC p₁ l₁ g (fun P ω =>
            (Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ_C ω) ϕ hϕ).qbar W R Finset.univ) ≤
          (1 + δ') * Q_star_raw + δ' * K_phi := by
        unfold Q_star_raw noReadLabelMean2DC outcomeRawPair
        dsimp only
        have hloss_expand : 8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * loss_ϕ =
            (1 / 2 : ℝ) * (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2DC p l g (fun P ω =>
              (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ)) +
            (1 / 2 : ℝ) * (8 * (1 + 1 / δ') * (R / (W.s : ℝ)) ^ 2 * partSingleMean2DC p₁ l₁ g (fun P ω =>
              (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).localTrace (mask τ P Z ω)ᶜ)) := by
          unfold loss_ϕ noReadLabelMean2DC outcomeRawPair selected; dsimp only; ring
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
    have hH_le_lin : H - C_qbar_S2 * N ≤
        (1 + 4 * δ') * Q_star_raw + 2 * δ' * K_phi := by
      have h1 := mul_le_mul_of_nonneg_right hprod_le hQ_raw_nn
      have h2 := mul_le_mul_of_nonneg_right hcoef_K hK_phi_nn
      linarith only [hH_le_raw, h1, h2,
        show (1 + δ' / (2 * W.α)) * ((1 + δ') * Q_star_raw + δ' * K_phi) =
          (1 + δ' / (2 * W.α)) * (1 + δ') * Q_star_raw + (1 + δ' / (2 * W.α)) * δ' * K_phi by ring]
    have h14_pos : 0 < 1 + 4 * δ' := by linarith only [hδ'0]
    have hH_div : (1 - 6 * δ') * H - C_qbar_S2 * N ≤
        Q_star_raw + 2 * δ' * K_phi := by
      have hinv1 : 1 - 6 * δ' ≤ 1 / (1 + 4 * δ') := by
        rw [le_div_iff₀ h14_pos]; nlinarith only [hδ'0, hδ'_sm]
      have hinv2 : 1 / (1 + 4 * δ') ≤ 1 := div_le_one_of_le₀ (by linarith only [hδ'0]) h14_pos.le
      have hm := mul_le_mul_of_nonneg_left hH_le_lin (show 0 ≤ 1 / (1 + 4 * δ') by positivity)
      have hcancel : 1 / (1 + 4 * δ') * ((1 + 4 * δ') * Q_star_raw + 2 * δ' * K_phi) =
          Q_star_raw + (1 / (1 + 4 * δ')) * (2 * δ' * K_phi) := by field_simp [h14_pos.ne']
      rw [hcancel] at hm
      have hS2_nn : 0 ≤ C_qbar_S2 * N :=
        mul_nonneg (by positivity) (hN)
      have hm1 := mul_le_mul_of_nonneg_right hinv1 hH_nn
      have hm2 := mul_le_mul_of_nonneg_right hinv2 hS2_nn
      have hm3 := mul_le_mul_of_nonneg_right hinv2 (show 0 ≤ 2 * δ' * K_phi by positivity)
      linarith only [hm, hm1, hm2, hm3,
        show 1 / (1 + 4 * δ') * (H - C_qbar_S2 * N) =
          1 / (1 + 4 * δ') * H - 1 / (1 + 4 * δ') * (C_qbar_S2 * N) by ring]
    -- 2c: Step 3 halves `(7.9)` using `h31_small` on `ϕ`
    have h31_ϕ := h31_small ϕ hϕ (fun x y hadj => (hϕ_lip x y hadj).trans
      (div_le_div_of_nonneg_right (by norm_num) hq0.le))
    have hsmall_bd : partSingleMean2DC p l g (fun P ω =>
          (Absorb.scalePair (partRawPair P φ_C ω) ϕ hϕ).qbar W R Finset.univ) -
        (2 * M_occ) * δ' * (s₁ ^ 2 * N) ≤
        (1 + δ') * K_phi := by
      unfold D_chiC at h31_ϕ
      simp only [Absorb.ZCase.kinetic_eq,Absorb.ZCase.occupation_eq] at h31_ϕ
      have hocc_sum : Absorb.ZCase.weightedOccupation ϕ g +
          s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R A_supp) g ≤
          2 * M_occ * (s₁ ^ 2 * N) := by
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
    have hδ_dom : (2 * M_occ / 2) * δ' * (s₁ ^ 2 * N) ≤
        (2 * M_occ) * δ * (s₁ ^ 2 * N) := by
      have hnn : 0 ≤ s₁ ^ 2 * N := by positivity
      have hcoef : (2 * M_occ / 2) * δ' ≤ (2 * M_occ) * δ := by
        dsimp only [δ']; nlinarith only [hM_occ_pos, hδ0]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hH_div, hhalves, hδ_dom]
  have hstep4_gain :
      (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q -
        (3 * δ') * K_phi -
        (2 * M_occ) * δ * (s₁ ^ 2 * N) -
        352 * N ≤
      D_phi := by
    have hgain := step4_excess_gain_part_2d (p₁ := p₁) (l₁ := l₁) D hL14q W hα_pos.le hα_hi
      hWstop_q hR hδ'0.le hδ'1 hA_cor ϕ hϕ
      hcore
      g (C_n := 2 * M_occ) (n_φ := s₁ ^ 2 * N)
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
            M_occ * s₁ ^ 2 * N := by
          refine (Finset.sum_le_sum fun x _ => ?_).trans hwo_ϕ_le
          have hχ1 : χ_rem x ^ 2 ≤ 1 := by
            have hmem := partStep4Chi_mem_Icc q A' none x
            nlinarith only [hmem.1, hmem.2]
          have h1 : (ϕ x * χ_rem x) ^ 2 ≤ ϕ x ^ 2 := by
            rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hχ1
          exact mul_le_mul_of_nonneg_right h1 (Absorb.ZCase.siteOccupation_nonneg x g)
        have hth_rem : s₁⁻¹ ^ 2 * occupation .d2 (thicken .d2 R
            (Finset.univ.filter fun x : Sites .d2 L => ϕ x * χ_rem x ≠ 0)) g ≤
            M_occ * s₁ ^ 2 * N := by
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
            2 * M_occ * (s₁ ^ 2 * N) := by
          linarith only [hwo_rem, hth_rem]
        have hm := mul_le_mul_of_nonneg_left hsum_rem hδ'0.le
        simp only [Absorb.ZCase.kinetic_eq,Absorb.ZCase.occupation_eq] at h31
        dsimp only [δ',χ_rem] at h31 hm ⊢
        linarith only [h31, hm])
    have hS3_mul : (352 / s₁ ^ 2) * occupation .d2 ((A_ex.biUnion (neighborhood .d2 q 3)).biUnion (cube q)) g ≤
        352 * N := by
      refine (mul_le_mul_of_nonneg_left hS3 (by positivity : 0 ≤ 352/s₁^2)).trans_eq ?_
      field_simp
    have hδ_dom : (2 * M_occ * δ') * (s₁ ^ 2 * N) ≤
        (2 * M_occ) * δ * (s₁ ^ 2 * N) := by
      have hnn : 0 ≤ s₁ ^ 2 * N := by positivity
      have hcoef : 2 * M_occ * δ' ≤ (2 * M_occ) * δ := by
        dsimp only [δ']; nlinarith only [hM_occ_pos, hδ0]
      exact mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hgain, hS3_mul, hδ_dom, mul_nonneg hδ'0.le hK_phi_nn]
  -- Step 5: Assemble via `Reduction2D.prop_7_2_reduction2_assembly`!
  let S1_val := s₁ ^ 2 * N
  let S2_val := N
  let S3_val := N
  let C_s1 : ℝ := (2 + (kappaConst .d2 + 1)) * M_occ
  let C_s2 : ℝ := C_kin_S2 + C_qbar_S2
  let C_ex : ℝ := 2 * step1ExConst2D + M_occ
  have hS1_nn : 0 ≤ S1_val := by dsimp only [S1_val]; positivity
  have hS2_nn : 0 ≤ S2_val := hN
  have hS3_nn : 0 ≤ S3_val := hN
  have hCs1_nn : 0 ≤ C_s1 := by
    dsimp only [C_s1]
    have hκ := Sec1.kappaConst_pos .d2
    positivity
  have hCs2_nn : 0 ≤ C_s2 := by dsimp only [C_s2, C_kin_S2, C_qbar_S2]; positivity
  have hC3_nn : (0:ℝ) ≤ 352 := by norm_num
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
  let G_E' := π_I.mean (fun I => Flex.activeExterior .d2 R (m) Iᶜ (Z) g) +
    step1ExConst2D * N + (8*(L:ℝ)/R^2)*nsq g
  have hGE_rel :
      (π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (m) * loss_ϕ) +
        A_vol - (R ^ 2 * μ) * n_E - (m) * Absorb.ZCase.weightedOccupation ψt_r g -
        C_ex * δ * S1_val ≤ G_E' := by
    have hocc_split := Outside.mean_occupation_split π_I ψ_r ψt_r
      (Absorb.psiHot_sq_add_psiTildeHot_sq q Ur) hsup g
    have hgrand_exp : π_I.mean (fun I => Flex.activeExterior .d2 R (m) Iᶜ (Z) g) =
        π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
        π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g -
          singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
        (m) * (n_E + loss_ϕ) - (m) * Absorb.ZCase.weightedOccupation ψt_r g := by
      have hI_eq : ∀ I : Region .d2 L, Flex.activeExterior .d2 R (m) Iᶜ (Z) g =
          R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
          (m) * occupation .d2 Iᶜ g := fun I => by
        change R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2 -
          (m) * occupation .d2 Iᶜ g = _
        ring
      simp_rw [hI_eq]
      have hlin : π_I.mean (fun I =>
          R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
          (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
          (m) * occupation .d2 Iᶜ g) =
          π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
          π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
          (m) * π_I.mean (fun I => occupation .d2 Iᶜ g) := by
        unfold Law.mean
        have hterm : ∀ I : Region .d2 L,
            π_I.weight I * (R ^ 2 * Outside.kineticTouching .d2 Iᶜ g +
              (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
              (m) * occupation .d2 Iᶜ g) =
            π_I.weight I * (R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) +
            π_I.weight I * (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g - singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) -
            (m) * (π_I.weight I * occupation .d2 Iᶜ g) := fun I => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hϕ_occ : Outside.weightedOccupation (fun x => Outside.extProfile π_I x * ψ_r x) g =
          n_E + loss_ϕ := htr_split.symm
      have hψt_occ : Outside.weightedOccupation ψt_r g = Absorb.ZCase.weightedOccupation ψt_r g := rfl
      rw [hlin, hocc_split, hϕ_occ, hψt_occ]
      ring
    have hslope_err : (m - R ^ 2 * μ) * n_E ≤ M_occ * δ * S1_val := by
      have h1 : (m - R ^ 2 * μ) * n_E ≤ δ' * n_E :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hslope_diff) hn_E_nn
      have h2 : δ' * n_E ≤ δ' * (M_occ * S1_val) :=
        mul_le_mul_of_nonneg_left hn_E_le_S1 hδ'0.le
      have hδ'_le : δ' ≤ δ := by dsimp only [δ']; linarith only [hδ0]
      have h3 : δ' * (M_occ * S1_val) ≤ δ * (M_occ * S1_val) :=
        mul_le_mul_of_nonneg_right hδ'_le (mul_nonneg hM_occ_pos.le hS1_nn)
      linarith only [h1, h2, h3, show δ * (M_occ * S1_val) = M_occ * δ * S1_val by ring]
    have hstep1_S1 : A_vol - 2 * step1ExConst2D * δ * S1_val -
        step1ExConst2D * N -
        (8*(L:ℝ)/R^2)*nsq g ≤
        π_I.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq g -
          singlets .d2 (Iᶜ ∩ Z) g / R ^ 2) := by
      dsimp only [S1_val]
      change A_vol - step1ExConst2D * (2*δ) * s₁^2 * N -
        step1ExConst2D*N - (8*(L:ℝ)/R^2)*nsq g ≤ _ at hstep1_mean
      linarith only [hstep1_mean]
    have hGE_def : G_E' = π_I.mean (fun I => Flex.activeExterior .d2 R (m) Iᶜ (Z) g) +
        step1ExConst2D * N +
        (8*(L:ℝ)/R^2)*nsq g := rfl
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
    dsimp only [S1_val,S2_val] at h1 h2 ⊢
    linear_combination hstep3_comb + h1 + h2
  have hstep4_weak :
      (1 / 441 : ℝ) * ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q - (3 * δ') * K_phi -
        C_s1 * δ * S1_val - 352 * S3_val ≤ D_phi := by
    have h1 : (2 * M_occ) * δ * S1_val ≤ C_s1 * δ * S1_val := by
      have hcoef : 2 * M_occ ≤ C_s1 := by
        dsimp only [C_s1]; have hκ := Sec1.kappaConst_pos .d2; nlinarith only [hκ, hM_occ_pos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hδ0.le) hS1_nn
    linarith only [hstep4_gain, h1]
  have hcut_k_weak :
      (1 - 3 * δ') * K_phi + K_tilde - C_s2 * S2_val ≤
      π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (m) * loss_ϕ := by
    have h1 : C_kin_S2 * S2_val ≤ C_s2 * S2_val := by
      have hcoef : C_kin_S2 ≤ C_s2 := by
        dsimp only [C_s2, C_qbar_S2]; linarith only [hM_occ_pos]
      exact mul_le_mul_of_nonneg_right hcoef hS2_nn
    linarith only [h2_kin, h1]
  have hasm := Reduction2D.prop_7_2_reduction2_assembly
    (α := W.α) (δ := δ) (δ' := 3 * δ') (C_cut := 2) (c_cls := 1 / 441)
    (C₃ := 352) (C_ex := C_ex) (C_s1 := C_s1) (C_s2 := C_s2)
    (κ_R := R ^ 2 * μ) (m := m)
    (kE := π_I.mean (fun I => R ^ 2 * Outside.kineticTouching .d2 Iᶜ g) - (m) * loss_ϕ)
    (K_phi := K_phi) (K_tilde := K_tilde) (H := H) (q_E := q_E) (D_phi := D_phi)
    (sum_A := ∑ Q ∈ A_ex, D_pos_physC p₁ l₁ q W R g Q)
    (n_tilde := Absorb.ZCase.weightedOccupation ψt_r g) (n_E := n_E) (A_vol := A_vol)
    (G_E := G_E') (S1 := S1_val) (S2 := S2_val) (S3 := S3_val)
    hα_lo hδ0 hδ_half (by positivity) (by dsimp only [δ']; linarith)
    (by norm_num) (by dsimp only [δ']; linarith)
    hK_phi_nn hq_nn hHq hH_nn hA_nn hS1_nn hS2_nn hS3_nn hsumA_nn hCs1_nn hCs2_nn hC3_nn
    hcut_k_weak hstep3_weak hstep4_weak hGE_rel hkn
  rw [hX_eq]
  change (1-δ)*(H - R^2*μ*n_E + A_vol) + δ/4*q_E + K_tilde -
    m * Absorb.ZCase.weightedOccupation ψt_r g + ((1/441:ℝ)/4) * _ ≤ _
  unfold S1_val S2_val S3_val C_s1 C_s2 C_ex C_kin_S2 C_qbar_S2 M_occ G_E' at hasm
  unfold reductionCost
  linarith only [hasm]

end PlanarCost

end ExactHubbard.Coherent
