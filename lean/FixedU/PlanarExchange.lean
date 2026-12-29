-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Active-region exchange for complex waves, adapted from SquareTJ.ReductionStep1_2D.
module

public import SquareTJ.ReductionStep1_2D
public import FixedU.ComplexSupport
import all SquareTJ.ReductionStep1_2D
public import WeakExchange.Outside
import all HubbardDoping.Spin.OneCell
import all WeakExchange.CrudeSigma
import Mathlib

@[expose] public section
noncomputable section
namespace SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D (mem_torusCellBonds_iff torusCellBonds_sdiff part_lo_flip_integral_eq
  part_lo_sector_singlets_le pairE_sum_le_of_omits dummy_one_sub_P_lo quad_sum_s1
  partCell_boundary_card_le partCell_omits_hyperplanes part_cutZone_card_le step1ExConst2D
  step1ExConst2D_pos boundary_biUnion_card_le_2d cube_boundary_card_le_2d surface_boundary_card_le_2d)

open Filter Topology MeasureTheory
open WeakExchange WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.NoRead SquareTJ.NoReadOutside2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate

variable {L : ℕ} [NeZero L]

lemma singlets_inside (E Z : Region .d2 L) (f : CWave .d2 L) :
    singlets .d2 (E ∩ Z) f + singlets .d2 (E \ Z) f ≤ singlets .d2 E f := by
  let B := bonds .d2 L (E ∩ Z)
  let D := bonds .d2 L (E \ Z)
  have hd : Disjoint B D := by
    refine Finset.disjoint_left.mpr fun e hb hd => ?_
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hd).1).1).2
      (Finset.mem_inter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1).2
  have hs : B ∪ D ⊆ bonds .d2 L E := by
    intro e he
    rcases Finset.mem_union.mp he with h|h
    · obtain ⟨hp,ha⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_inter.mp hx).1,(Finset.mem_inter.mp hy).1⟩,ha⟩
    · obtain ⟨hp,ha⟩ := Finset.mem_filter.mp h
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hy).1⟩,ha⟩
  unfold singlets
  rw [← add_div, ← Finset.sum_union hd]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hs fun e _ _ => ?_) (by norm_num)
  rw [Crossover.qf_singletMat]
  exact Crossover.sngl_nonneg _ _ _

set_option maxHeartbeats 800000 in
/-- Exact single-cell exchange lower bound for a `PartDraw` cell `D = partCell P J`:
`a_ex * |D| * (∫_{|B_J ∩ D| ≤ τ |D|} W_ω dω) ≤ a_ex * |D| * nsq f - singlets .d2 D f + (4 τ |D| + |∂D|) * nsq f`. -/
private lemma partCell_exchange_lower {p l : ℕ} [NeZero p]
    (hL : IsEvenTorusSize L) (hp : CellParams L p l) (h2l : 2 * l < L)
    (P : PartDraw .d2 L p l) (J : CellIndex .d2 p) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : CWave .d2 L) :
    let D := partCell P J
    let φ := f
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω =>
      if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then partSpinLabelWeight P φ ω else 0) m ∧
    exchangeDensity 2 * (D.card : ℝ) *
      (∫ ω, (if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then
        partSpinLabelWeight P φ ω else 0) ∂m) ≤
      exchangeDensity 2 * (D.card : ℝ) * nsq f - singlets .d2 D f +
        (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * nsq f := by
  intro D φ m
  have hsplit : (fun ω : CellIndex .d2 p → Label (Sites .d2 L) =>
      if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then partSpinLabelWeight P φ ω else 0) =
      fun ω => ∑ X : Finset (Sites .d2 L),
        if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then
          ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0 := by
    funext ω; unfold partSpinLabelWeight partLabelAmp
    by_cases h : (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ)
    · simp only [h, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ => rfl
    · simp only [h, ↓reduceIte, Finset.sum_const_zero]
  have hint_X : ∀ X : Finset (Sites .d2 L),
      Integrable (fun ω => if (((ω J).2 ∩ D).card : ℝ) ≤ τ * (D.card : ℝ) then
        ‖ampl (partCellOf P) X ω (holeVec φ X)‖ ^ 2 else 0) m := fun X =>
    (part_lo_flip_integral_eq hp h2l.le P X (holeVec φ X) (holeVec_dummy φ X) J τ).1
  refine ⟨by rw [hsplit]; exact integrable_finsetSum _ fun X _ => hint_X X, ?_⟩
  rw [hsplit, integral_finsetSum _ fun X _ => hint_X X]
  -- Express `singlets .d2 D f` as sum over `X` of `∑_{e ∈ torusCellBonds L (D \ X)} pairE e (holeVec φ X)`
  have hsing_X : singlets .d2 D f =
      ∑ X : Finset (Sites .d2 L),
        ∑ e ∈ (torusCellBonds L (HubbardDoping.Body.cellSites (partCellOf P) X J) :
            Finset (Sites .d2 L × Sites .d2 L)),
          pairE e.1 e.2 (holeVec φ X) := by
    have hLgt1 : L ≠ 1 := by have := hL.1; omega
    have h1_ne : (1 : ZMod L) ≠ 0 := by
      intro h0; have hv := congrArg ZMod.val h0
      rw [ZMod.val_zero, ZMod.val_one'' hLgt1] at hv; omega
    let TBD : Finset (Sites .d2 L × Sites .d2 L) := torusCellBonds L D
    have hA_eq : ∀ X : Finset (Sites .d2 L), HubbardDoping.Body.cellSites (partCellOf P) X J = D \ X := fun X => by
      ext z; simp only [HubbardDoping.Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      rw [partCellOf_eq_iff hp h2l.le P z J]
    have hbond_part : ∀ (e : Sites .d2 L × Sites .d2 L), e ∈ bonds .d2 L D ↔
        (e ∈ TBD ∨ Prod.swap e ∈ TBD) := by
      intro ⟨x, y⟩
      constructor
      · intro he
        obtain ⟨hprod, hne, a, h | h⟩ := Finset.mem_filter.mp he
        · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
          exact Or.inl ((mem_torusCellBonds_iff D (x, y)).mpr ⟨a, hx, hy, h⟩)
        · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
          exact Or.inr ((mem_torusCellBonds_iff D (y, x)).mpr ⟨a, hy, hx, h⟩)
      · rintro (h | h)
        · obtain ⟨a, hx, hy, heq⟩ := (mem_torusCellBonds_iff D (x, y)).mp h
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_, a, Or.inl heq⟩
          intro h0
          have hc : x a = x a + (Pi.single a (1 : ZMod L) : Site 2 L) a := congrFun (h0.trans heq) a
          rw [Pi.single_eq_same] at hc
          exact h1_ne (by linear_combination -hc)
        · obtain ⟨a, hy, hx, heq⟩ := (mem_torusCellBonds_iff D (y, x)).mp h
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, ?_, a, Or.inr heq⟩
          intro h0
          have hc : y a = y a + (Pi.single a (1 : ZMod L) : Site 2 L) a := congrFun (h0.symm.trans heq) a
          rw [Pi.single_eq_same] at hc
          exact h1_ne (by linear_combination -hc)
    have hdisj_D : Disjoint TBD (TBD.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨a₁, _, _, heq1⟩ := (mem_torusCellBonds_iff D e).mp he1
      rcases Finset.mem_image.mp he2 with ⟨e', he', hsw⟩
      obtain ⟨a₂, _, _, heq2⟩ := (mem_torusCellBonds_iff D e').mp he'
      have hfst : e'.2 = e.1 := congrArg Prod.fst hsw
      have hsnd : e'.1 = e.2 := congrArg Prod.snd hsw
      have h20 : (Pi.single a₁ (1 : ZMod L) : Site 2 L) + (Pi.single a₂ (1 : ZMod L) : Site 2 L) = 0 := by
        funext j
        have c1 := congrFun (heq2.symm.trans hfst) j
        have c2 := congrFun (hsnd.trans heq1) j
        dsimp only [Pi.add_apply, Pi.zero_apply] at c1 c2 ⊢; linear_combination c1 - c2
      by_cases ha : a₁ = a₂
      · subst ha
        have hv : (2 : ZMod L) = 0 := by
          have hc := congrFun h20 a₁; simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at hc
          linear_combination hc
        have hval := congrArg ZMod.val hv
        rw [ZMod.val_zero, show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num,
          ZMod.val_natCast_of_lt (by have := hL.1; omega : 2 < L)] at hval
        omega
      · have hc := congrFun h20 a₁
        simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne ha, add_zero, Pi.zero_apply] at hc
        exact h1_ne hc
    have hbu_eq : bonds .d2 L D = TBD ∪ TBD.image Prod.swap := by
      ext e; rw [hbond_part e, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr ⟨Prod.swap e, h, Prod.swap_swap e⟩
      · rintro (h | ⟨e', h', rfl⟩); exact Or.inl h; exact Or.inr (by simpa using h')
    have hsing_tcb : singlets .d2 D f = ∑ e ∈ TBD, Crossover.sngl e.1 e.2 f := by
      unfold singlets; rw [hbu_eq, Finset.sum_union hdisj_D,
        Finset.sum_image (fun _ _ _ _ h => Prod.swap_injective h)]
      simp_rw [Crossover.qf_singletMat]
      have hsym : ∀ e : Sites .d2 L × Sites .d2 L, Crossover.sngl e.2 e.1 f = Crossover.sngl e.1 e.2 f := by
        intro e; unfold Crossover.sngl; refine Finset.sum_congr rfl fun η _ => ?_
        have : swapAt e.2 e.1 η = swapAt e.1 e.2 η := by simp [swapAt, Equiv.swap_comm]
        rw [this]
        by_cases h1 : η e.1 = none <;> by_cases h2 : η e.2 = none <;> simp [h1, h2]
      have hsw2 : ∑ e ∈ TBD, Crossover.sngl e.swap.1 e.swap.2 f = ∑ e ∈ TBD, Crossover.sngl e.1 e.2 f :=
        Finset.sum_congr rfl fun e _ => hsym e
      rw [hsw2]
      ring
    rw [hsing_tcb]
    have hper_e : ∀ e ∈ TBD,
        Crossover.sngl e.1 e.2 f = ∑ X : Finset (Sites .d2 L),
          if e.1 ∉ X ∧ e.2 ∉ X then pairE e.1 e.2 (holeVec φ X) else 0 := by
      intro e _
      unfold Crossover.sngl
      rw [sum_conf]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases h12 : e.1 ∉ X ∧ e.2 ∉ X
      · rw [ite_eq_left h12]
        unfold pairE
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases hdom : ∀ z ∈ X, σ z = 0
        · rw [ite_eq_left hdom]
          have hx : mkConf X σ e.1 ≠ none := by simp [mkConf, h12.1]
          have hy : mkConf X σ e.2 ≠ none := by simp [mkConf, h12.2]
          have hsw : swapAt e.1 e.2 (mkConf X σ) = mkConf X (swapCfg e.1 e.2 σ) := by
            funext z; simp only [swapAt, Function.comp_apply, mkConf, swapCfg]
            by_cases h1 : z = e.1
            · subst h1; simp [h12.1, h12.2]
            · by_cases h2 : z = e.2
              · subst h2; simp [h12.1, h12.2]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          have hdom_sw : ∀ z ∈ X, swapCfg e.1 e.2 σ z = 0 := fun z hz => by
            have h1 : z ≠ e.1 := fun h => h12.1 (h ▸ hz)
            have h2 : z ≠ e.2 := fun h => h12.2 (h ▸ hz)
            simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne h1 h2] using hdom z hz
          rw [ite_eq_left ⟨hx, hy⟩, hsw, holeVec_eq, holeVec_eq, ite_eq_left hdom, ite_eq_left hdom_sw]
          rw [norm_sub_rev]
        · have hdom_sw : ¬ ∀ z ∈ X, swapCfg e.1 e.2 σ z = 0 := by
            intro h; apply hdom; intro z hz
            have h1 : z ≠ e.1 := fun he => h12.1 (he ▸ hz)
            have h2 : z ≠ e.2 := fun he => h12.2 (he ▸ hz)
            simpa [swapCfg, Equiv.swap_apply_of_ne_of_ne h1 h2] using h z hz
          rw [ite_eq_right hdom, holeVec_eq, holeVec_eq, ite_eq_right hdom, ite_eq_right hdom_sw]
          simp
      · rw [ite_eq_right h12]
        refine Finset.sum_eq_zero fun σ _ => ?_
        split_ifs with hdom hmk
        · exfalso; apply h12
          exact ⟨fun h => hmk.1 (by simp [mkConf, h]), fun h => hmk.2 (by simp [mkConf, h])⟩
        · rfl
        · rfl
    rw [Finset.sum_congr rfl hper_e, Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hfilt : torusCellBonds L (HubbardDoping.Body.cellSites (partCellOf P) X J) =
        TBD.filter fun e => e.1 ∉ X ∧ e.2 ∉ X :=
      (congrArg (torusCellBonds L) (hA_eq X)).trans (torusCellBonds_sdiff L D X)
    rw [hfilt]
    exact (Finset.sum_filter (p := fun e : Sites .d2 L × Sites .d2 L => e.1 ∉ X ∧ e.2 ∉ X)
      (f := fun e : Sites .d2 L × Sites .d2 L => pairE e.1 e.2 (holeVec φ X)) (s := TBD)).symm
  -- Express `nsq f` as `∑ X, sqn (holeVec φ X)`
  have hnsq_X : nsq f = ∑ X : Finset (Sites .d2 L), sqn (holeVec φ X) := by
    unfold nsq; rw [sum_conf]
    refine Finset.sum_congr rfl fun X _ => ?_
    unfold sqn
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [holeVec_eq]; split_ifs
    · rfl
    · simp
  -- Combine per-`X` low-flip + high-flip bounds
  rw [hsing_X, hnsq_X, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [(part_lo_flip_integral_eq hp h2l.le P X (holeVec φ X) (holeVec_dummy φ X) J τ).2]
  set A := HubbardDoping.Body.cellSites (partCellOf P) X J
  set S_lo := (Finset.range (A.card / 2 + 1)).filter fun ν : ℕ => (ν : ℝ) ≤ τ * (D.card : ℝ)
  set P_lo : Op (Sites .d2 L) := ∑ ν ∈ S_lo, spinProj A (A.card - 2 * ν)
  have hqsum : (∑ ν ∈ S_lo, quad (spinProj A (A.card - 2 * ν)) (holeVec φ X)) =
      quad P_lo (holeVec φ X) := (quad_sum_s1 S_lo _ _).symm
  rw [hqsum]
  obtain ⟨hsqP, hsq1mP, hlo_bd, hsplit_s⟩ :=
    part_lo_sector_singlets_le hL P X (holeVec φ X) J hτ
  have hsqP' : sqn (P_lo *ᵥ holeVec φ X) = quad P_lo (holeVec φ X) := hsqP
  have hsq1mP' : sqn ((1 - P_lo) *ᵥ holeVec φ X) = sqn (holeVec φ X) - quad P_lo (holeVec φ X) := hsq1mP
  have hlo_bd' : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (P_lo *ᵥ holeVec φ X)) ≤
      4 * τ * (D.card : ℝ) * quad P_lo (holeVec φ X) := hlo_bd
  have hsplit_s' : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (holeVec φ X)) =
      (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
        pairE e.1 e.2 (P_lo *ᵥ holeVec φ X)) +
      (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
        pairE e.1 e.2 ((1 - P_lo) *ᵥ holeVec φ X)) := hsplit_s
  have hhi_bd' : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 ((1 - P_lo) *ᵥ holeVec φ X)) ≤
      (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) *
        (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) := by
    have h0 := pairE_sum_le_of_omits hL hp h2l P J X ((1 - P_lo) *ᵥ holeVec φ X)
      (dummy_one_sub_P_lo P X (holeVec φ X) (holeVec_dummy φ X) J S_lo)
    rw [hsq1mP'] at h0
    exact h0
  have hqP_nn : 0 ≤ quad P_lo (holeVec φ X) := by
    rw [← hsqP']; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqP_le : quad P_lo (holeVec φ X) ≤ sqn (holeVec φ X) := by
    have h1m_nn : 0 ≤ sqn ((1 - P_lo) *ᵥ holeVec φ X) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hsq1mP']
  have hbd_nn : (0 : ℝ) ≤ ((boundary .d2 L D).card : ℝ) := Nat.cast_nonneg _
  have hD_nn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  have hlo_dom : 4 * τ * (D.card : ℝ) * quad P_lo (holeVec φ X) ≤
      4 * τ * (D.card : ℝ) * sqn (holeVec φ X) :=
    mul_le_mul_of_nonneg_left hqP_le (mul_nonneg (mul_nonneg (by norm_num) hτ) hD_nn)
  have hbd_dom : ((boundary .d2 L D).card : ℝ) * (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) ≤
      ((boundary .d2 L D).card : ℝ) * sqn (holeVec φ X) := by
    have := mul_nonneg hbd_nn hqP_nn; linarith
  have hhi_exp : (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) *
      (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) =
      exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
      exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) +
      ((boundary .d2 L D).card : ℝ) * (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) := by ring
  have hadd_exp : (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X) =
      4 * τ * (D.card : ℝ) * sqn (holeVec φ X) + ((boundary .d2 L D).card : ℝ) * sqn (holeVec φ X) := by ring
  have hpair_le : (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (holeVec φ X)) ≤
      (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X) +
      exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
      exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) := by
    calc (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
            pairE e.1 e.2 (holeVec φ X))
        = (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
            pairE e.1 e.2 (P_lo *ᵥ holeVec φ X)) +
          (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
            pairE e.1 e.2 ((1 - P_lo) *ᵥ holeVec φ X)) := hsplit_s'
      _ ≤ 4 * τ * (D.card : ℝ) * quad P_lo (holeVec φ X) +
          (exchangeDensity 2 * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) *
            (sqn (holeVec φ X) - quad P_lo (holeVec φ X)) := add_le_add hlo_bd' hhi_bd'
      _ ≤ 4 * τ * (D.card : ℝ) * sqn (holeVec φ X) +
          (exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
            exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) +
            ((boundary .d2 L D).card : ℝ) * sqn (holeVec φ X)) := by
          rw [hhi_exp]; exact add_le_add hlo_dom (add_le_add le_rfl hbd_dom)
      _ = (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X) +
          exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
          exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) := by ring
  change exchangeDensity 2 * (D.card : ℝ) * quad P_lo (holeVec φ X) ≤
    exchangeDensity 2 * (D.card : ℝ) * sqn (holeVec φ X) -
    (∑ e ∈ (torusCellBonds L A : Finset (Sites .d2 L × Sites .d2 L)),
      pairE e.1 e.2 (holeVec φ X)) +
    (4 * τ * (D.card : ℝ) + ((boundary .d2 L D).card : ℝ)) * sqn (holeVec φ X)
  linarith only [hpair_le]

set_option maxHeartbeats 1200000 in
open Classical in
/-- **Deterministic Step 1 exterior exchange bound on a single `PartDraw .d2 L p l`:**
holds for EVERY partition draw `P : PartDraw .d2 L p l` without needing shift averaging! -/
theorem part_exterior_exchange_step1_2d {q p l : ℕ} [NeZero p]
    (hL : IsEvenTorusSize L) (D : Grid .d2 L q) (hp : CellParams L p l)
    {τ A : ℝ} {u : Sites .d2 L → Kind}
    (h2lq : 2 * l ≤ q) (hqL : q ≤ L) (h4lL : 4 * l + 1 < L) (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (I : Region .d2 L) (S₁ S_surf : Finset (Sites .d2 L))
    (hS₁ : S₁ ⊆ nonVoidCubes .d2 L q u)
    (hcov : Iᶜ ∩ nonVoidZone .d2 L q u ⊆ S₁.biUnion (enlarged .d2 L q))
    (hS_surf : S_surf ⊆ corners .d2 L q)
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (P : PartDraw .d2 L p l) (f : CWave .d2 L) :
    let Z := nonVoidZone .d2 L q u
    (∫ ω, partSpinLabelWeight P f ω *
        (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ))
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)) -
      step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f -
      8 * (L : ℝ) * nsq f ≤
    exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) * nsq f - singlets .d2 (Iᶜ ∩ Z) f := by
  intro Z
  let E := Iᶜ
  let φ := f
  let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  let a_ex := exchangeDensity 2
  have hl : 1 ≤ l := hp.l_pos
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hq0 : (0 : ℝ) < q := by exact_mod_cast D.positive
  have h2lL : 2 * l < L := by omega
  have ha_pos : 0 < a_ex := Sec1.exchangeDensity_pos .d2
  have ha_le4 : a_ex ≤ 4 := by
    have h1 := exchangeDensity_div_two_mul_le_one 2
    have h2 : (2 * (2 : ℕ) : ℝ) = 4 := by norm_num
    rw [div_le_one (by norm_num : (0 : ℝ) < 2 * (2 : ℕ))] at h1
    linarith
  have ha_div_le : a_ex / (2 * Dim.d2.toReal) ≤ 1 := by
    have := exchangeDensity_div_two_mul_le_one 2
    simpa [Dim.toReal] using this
  let U₁ : Region .d2 L := S₁.biUnion (enlarged .d2 L q)
  have hU₁_sub_Y : U₁ ⊆ Z := fun x hx => by
    rcases Finset.mem_biUnion.mp hx with ⟨c, hc, hxc⟩
    exact Finset.mem_biUnion.mpr ⟨c, hS₁ hc, hxc⟩
  have hEY_card_le : ((E ∩ Z).card : ℝ) ≤ 9 * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
    have hnat : (E ∩ Z).card ≤ S₁.card * (3 * q) ^ 2 :=
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
        ((Finset.sum_le_sum fun c hc => by
          simpa [Dim.toNat] using enlarged_card_le D.positive D.divides (Finset.mem_filter.mp (hS₁ hc)).1).trans
          (by rw [Finset.sum_const, smul_eq_mul]))
    have hr : ((E ∩ Z).card : ℝ) ≤ (S₁.card : ℝ) * (3 * (q : ℝ)) ^ 2 := by exact_mod_cast hnat
    linarith
  have hU₁_bd_le : ((boundary .d2 L U₁).card : ℝ) ≤ 36 * ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
    have hnat : (boundary .d2 L U₁).card ≤ S₁.card * (36 * q) := by
      refine (boundary_biUnion_card_le_2d S₁ (enlarged .d2 L q)).trans ?_
      refine (Finset.sum_le_sum fun c hc => ?_).trans (by rw [Finset.sum_const, smul_eq_mul])
      have heq : enlarged .d2 L q c = (enlargedCorners .d2 L q 1 c).biUnion (cube q) := by
        simp [enlarged, enlargedCorners]
      rw [heq]
      refine (boundary_biUnion_card_le_2d _ _).trans ?_
      refine (Finset.sum_le_sum fun a _ => cube_boundary_card_le_2d D.positive hqL a).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      have hec : (enlargedCorners .d2 L q 1 c).card ≤ 9 := by
        simpa [Dim.toNat] using enlargedCorners_card_le D.positive D.divides 1 (Finset.mem_filter.mp (hS₁ hc)).1
      nlinarith
    have hr : ((boundary .d2 L U₁).card : ℝ) ≤ 36 * (q : ℝ) * (S₁.card : ℝ) := by
      have : ((boundary .d2 L U₁).card : ℝ) ≤ (S₁.card : ℝ) * (36 * (q : ℝ)) := by exact_mod_cast hnat
      linarith
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hql : (q : ℝ) ≤ ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 := by
      have : ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 = (l : ℝ) * (q : ℝ) := by field_simp [hq0.ne']
      rw [this]; exact le_mul_of_one_le_left hq0.le hl1
    nlinarith [Nat.cast_nonneg (α := ℝ) S₁.card]
  have hE_bd_le : ((boundary .d2 L E).card : ℝ) ≤ 4 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by
    have h1 := surface_boundary_card_le_2d D.positive hA I S_surf hrim hplanes
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc ((boundary .d2 L E).card : ℝ)
        ≤ 4 * A * (q : ℝ) * (S_surf.card : ℝ) := h1
      _ ≤ (l : ℝ) * (4 * A * (q : ℝ) * (S_surf.card : ℝ)) := le_mul_of_one_le_left (by positivity) hl1
      _ = 4 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by ring
  have hEsdiff_bd_le : ((boundary .d2 L (E \ Z)).card : ℝ) ≤
      ((boundary .d2 L E).card : ℝ) + ((boundary .d2 L U₁).card : ℝ) := by
    have hsub : boundary .d2 L (E \ Z) ⊆ boundary .d2 L E ∪ (boundary .d2 L U₁).image Prod.swap := by
      intro e he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨hx_sd, hy_nsd⟩ := Finset.mem_product.mp hprod
      obtain ⟨hx_E, hx_nY⟩ := Finset.mem_sdiff.mp hx_sd
      have hy_not : e.2 ∉ E \ Z := Finset.mem_compl.mp hy_nsd
      by_cases hy_E : e.2 ∈ E
      · refine Finset.mem_union_right _ ?_
        have hy_Y : e.2 ∈ Z := by_contra fun hn => hy_not (Finset.mem_sdiff.mpr ⟨hy_E, hn⟩)
        have hy_U₁ : e.2 ∈ U₁ := hcov (Finset.mem_inter.mpr ⟨hy_E, hy_Y⟩)
        have hx_nU₁ : e.1 ∉ U₁ := fun h => hx_nY (hU₁_sub_Y h)
        exact Finset.mem_image.mpr ⟨(e.2, e.1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy_U₁, Finset.mem_compl.mpr hx_nU₁⟩,
            hadj.symm⟩, by cases e; rfl⟩
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_E, Finset.mem_compl.mpr hy_E⟩, hadj⟩)
    exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_image_le _)
  let cutZone := (E ∩ Z).filter fun z => ¬(partCell P (partCellOf P z) ⊆ E ∩ Z)
  let goodCells : Finset (CellIndex .d2 p) := Finset.univ.filter fun J => partCell P J ⊆ E ∩ Z
  have hgood_disj : (goodCells : Set (CellIndex .d2 p)).PairwiseDisjoint (partCell P) := fun J₁ _ J₂ _ hne =>
    partCell_pairwiseDisjoint hp h2lL.le P (Finset.mem_univ J₁) (Finset.mem_univ J₂) hne
  have hEY_part : E ∩ Z = cutZone ∪ goodCells.biUnion (partCell P) := by
    ext z
    simp only [cutZone, goodCells, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · intro hz
      by_cases hsub_c : partCell P (partCellOf P z) ⊆ E ∩ Z
      · exact Or.inr ⟨partCellOf P z, hsub_c, mem_partCell_partCellOf hp h2lL.le P z⟩
      · exact Or.inl ⟨hz, hsub_c⟩
    · rintro (⟨hz, _⟩ | ⟨J, hsub_c, hzJ⟩)
      · exact hz
      · exact hsub_c hzJ
  have hcut_disj : Disjoint cutZone (goodCells.biUnion (partCell P)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨J, hJ, hzJ⟩ := Finset.mem_biUnion.mp hz2
    have heq : partCellOf P z = J := (partCellOf_eq_iff hp h2lL.le P z J).mpr hzJ
    exact (Finset.mem_filter.mp hz1).2 (heq ▸ (Finset.mem_filter.mp hJ).2)
  have hE_card_eq : (E.card : ℝ) =
      ((E \ Z).card : ℝ) + (cutZone.card : ℝ) + ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := by
    have h1 : E.card = (E \ Z).card + (E ∩ Z).card := by rw [add_comm, Finset.card_inter_add_card_sdiff]
    have h2 : (E ∩ Z).card = cutZone.card + ∑ J ∈ goodCells, (partCell P J).card := by
      rw [hEY_part, Finset.card_union_of_disjoint hcut_disj, Finset.card_biUnion hgood_disj]
    rw [h1, h2]; push_cast; ring
  have hsum_good_le : ∑ J ∈ goodCells, ((partCell P J).card : ℝ) ≤ ((E ∩ Z).card : ℝ) := by
    have h2 : (E ∩ Z).card = cutZone.card + ∑ J ∈ goodCells, (partCell P J).card := by
      rw [hEY_part, Finset.card_union_of_disjoint hcut_disj, Finset.card_biUnion hgood_disj]
    have hr : ((E ∩ Z).card : ℝ) = (cutZone.card : ℝ) + ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := by
      rw [h2]; push_cast; rfl
    linarith [Nat.cast_nonneg (α := ℝ) cutZone.card]
  -- Deterministic wall-boundary bound: `∑ J ∈ goodCells, |∂(partCell P J)| ≤ (8 / l) * |E ∩ Z|`
  have hgood_bd_sum : ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ) ≤
      (8 / (l : ℝ)) * ((E ∩ Z).card : ℝ) := by
    calc ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)
        ≤ ∑ J ∈ goodCells, (8 / (l : ℝ)) * ((partCell P J).card : ℝ) := by
          refine Finset.sum_le_sum fun J _ => ?_
          have hb : ((boundary .d2 L (partCell P J)).card : ℝ) ≤ 8 * (l : ℝ) := by
            exact_mod_cast partCell_boundary_card_le hp h2lL P J
          have hc : (l : ℝ) ^ 2 ≤ ((partCell P J).card : ℝ) := by
            exact_mod_cast partCell_card_ge hp h2lL.le P J
          have h1 : 8 * (l : ℝ) ≤ (8 / (l : ℝ)) * ((partCell P J).card : ℝ) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hl0]; nlinarith
          exact hb.trans h1
      _ = (8 / (l : ℝ)) * ∑ J ∈ goodCells, ((partCell P J).card : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (8 / (l : ℝ)) * ((E ∩ Z).card : ℝ) := mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
  -- Pointwise bound on `|Ω_ω ∩ E|`
  have hreg_card_le : ∀ ω : CellIndex .d2 p → Label (Sites .d2 L),
      (((partNoReadRegion τ P Z ω ∩ E).card : ℝ)) ≤
        (cutZone.card : ℝ) +
          ∑ J ∈ goodCells,
            if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
              ((partCell P J).card : ℝ) else 0 := by
    intro ω
    have hsub_reg : partNoReadRegion τ P Z ω ∩ E ⊆
        cutZone ∪ (goodCells.filter fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)).biUnion (partCell P) := by
      intro x hx
      obtain ⟨hx_om, hx_E⟩ := Finset.mem_inter.mp hx
      obtain ⟨hsubZ, hlow⟩ := (mem_partNoReadRegion_iff hp h2lL.le).mp hx_om
      have hx_Z : x ∈ Z := hsubZ (mem_partCell_partCellOf hp h2lL.le P x)
      have hx_EY : x ∈ E ∩ Z := Finset.mem_inter.mpr ⟨hx_E, hx_Z⟩
      by_cases hg : partCell P (partCellOf P x) ⊆ E ∩ Z
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨partCellOf P x,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hlow⟩,
          mem_partCell_partCellOf hp h2lL.le P x⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx_EY, hg⟩)
    have hnat : (partNoReadRegion τ P Z ω ∩ E).card ≤
        cutZone.card + ∑ J ∈ goodCells.filter (fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)),
          (partCell P J).card := by
      refine ((Finset.card_le_card hsub_reg).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left ?_ _)
      rw [Finset.card_biUnion (hgood_disj.subset (Finset.filter_subset _ _))]
    have hr : (((partNoReadRegion τ P Z ω ∩ E).card : ℝ)) ≤
        (cutZone.card : ℝ) + ∑ J ∈ goodCells.filter (fun J =>
          (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ)),
          ((partCell P J).card : ℝ) := by exact_mod_cast hnat
    rwa [Finset.sum_filter] at hr
  -- Integrate `W_ω * a_ex * |Ω_ω ∩ E|`
  have hint_lhs : Integrable (fun ω => partSpinLabelWeight P φ ω *
      (a_ex * (((partNoReadRegion τ P Z ω ∩ E).card : ℝ)))) m := by
    refine integrable_part_by_region τ P Z
      (fun Ω₀ ω => partSpinLabelWeight P φ ω * (a_ex * (((Ω₀ ∩ E).card : ℝ)))) fun Ω₀ => ?_
    exact (integral_partSpinLabelWeight P φ).1.mul_const _
  have hint_good : ∀ J ∈ goodCells, Integrable (fun ω =>
      a_ex * ((partCell P J).card : ℝ) *
        (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0)) m := fun J _ =>
    (partCell_exchange_lower hL hp h2lL P J hτ f).1.const_mul _
  have hint_rhs : Integrable (fun ω =>
      a_ex * (cutZone.card : ℝ) * partSpinLabelWeight P φ ω +
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0)) m :=
    ((integral_partSpinLabelWeight P φ).1.const_mul _).add (integrable_finsetSum goodCells hint_good)
  have hint_mono :
      (∫ ω, partSpinLabelWeight P φ ω * (a_ex * (((partNoReadRegion τ P Z ω ∩ E).card : ℝ))) ∂m) ≤
      a_ex * (cutZone.card : ℝ) * nsq f +
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (∫ ω, (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0) ∂m) := by
    refine (integral_mono hint_lhs hint_rhs fun ω => ?_).trans (le_of_eq ?_)
    · have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hreg_card_le ω) ha_pos.le)
        (partSpinLabelWeight_nonneg P φ ω)
      refine h1.trans (le_of_eq ?_)
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun J _ => ?_
        split_ifs <;> ring
    · rw [integral_add ((integral_partSpinLabelWeight P φ).1.const_mul _)
        (integrable_finsetSum goodCells hint_good),
        integral_const_mul, (integral_partSpinLabelWeight P φ).2, 
        integral_finsetSum goodCells hint_good]
      congr 1
      refine Finset.sum_congr rfl fun J _ => integral_const_mul ..
  -- Apply `partCell_exchange_lower` to every `J ∈ goodCells`
  have hgood_sum_ex :
      ∑ J ∈ goodCells, a_ex * ((partCell P J).card : ℝ) *
        (∫ ω, (if (((ω J).2 ∩ partCell P J).card : ℝ) ≤ τ * ((partCell P J).card : ℝ) then
          partSpinLabelWeight P φ ω else 0) ∂m) ≤
      a_ex * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) * nsq f -
        (∑ J ∈ goodCells, singlets .d2 (partCell P J) f) +
        (4 * τ * ((E ∩ Z).card : ℝ) + ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f := by
    have hsum := Finset.sum_le_sum fun J (hJ : J ∈ goodCells) =>
      (partCell_exchange_lower hL hp h2lL P J hτ f).2
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
    have hτ_le : 4 * τ * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) ≤ 4 * τ * ((E ∩ Z).card : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_good_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hτ_le (nsq_nonneg f)
    linarith only [hsum, hmul]
  -- 5-way bond decomposition of `singlets .d2 E f`
  have hsing_decomp :
      singlets .d2 E f ≤
        singlets .d2 (E \ Z) f +
          (2 * ((boundary .d2 L U₁).card : ℝ) +
            (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
            4 * (cutZone.card : ℝ)) * nsq f +
          ∑ J ∈ goodCells, singlets .d2 (partCell P J) f := by
    let B_sdiff := bonds .d2 L (E \ Z)
    let B_cross := (bonds .d2 L E).filter fun e =>
      (e.1 ∈ E \ Z ∧ e.2 ∈ E ∩ Z) ∨ (e.1 ∈ E ∩ Z ∧ e.2 ∈ E \ Z)
    let B_wall_good := goodCells.biUnion fun J => boundary .d2 L (partCell P J)
    let B_cut := (bonds .d2 L E).filter fun e => e.1 ∈ cutZone ∨ e.2 ∈ cutZone
    have hbonds_cover :
        bonds .d2 L E ⊆ B_sdiff ∪ B_cross ∪ B_wall_good ∪ B_cut ∪
          goodCells.biUnion (fun J => bonds .d2 L (partCell P J)) := by
      intro e he
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
      obtain ⟨hxE, hyE⟩ := Finset.mem_product.mp hprod
      by_cases hxY : e.1 ∈ Z <;> by_cases hyY : e.2 ∈ Z
      · have hxEY : e.1 ∈ E ∩ Z := Finset.mem_inter.mpr ⟨hxE, hxY⟩
        have hyEY : e.2 ∈ E ∩ Z := Finset.mem_inter.mpr ⟨hyE, hyY⟩
        by_cases hgood1 : partCell P (partCellOf P e.1) ⊆ E ∩ Z
        · by_cases hsame : partCellOf P e.1 = partCellOf P e.2
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨partCellOf P e.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_partCell_partCellOf hp h2lL.le P e.1,
                hsame ▸ mem_partCell_partCellOf hp h2lL.le P e.2⟩, hadj⟩⟩)
          · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨partCellOf P e.1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_partCell_partCellOf hp h2lL.le P e.1,
                  Finset.mem_compl.mpr fun hm => hsame ((partCellOf_eq_iff hp h2lL.le P e.2 _).mpr hm).symm⟩, hadj⟩⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, Or.inl (Finset.mem_filter.mpr ⟨hxEY, hgood1⟩)⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
            Or.inr ⟨Finset.mem_inter.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,
            Or.inl ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_inter.mpr ⟨hyE, hyY⟩⟩⟩))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hxE, hxY⟩, Finset.mem_sdiff.mpr ⟨hyE, hyY⟩⟩, hadj⟩))))
    have hCross_card : B_cross.card ≤ 2 * (boundary .d2 L U₁).card := by
      have hsub_cr : B_cross ⊆ boundary .d2 L U₁ ∪ (boundary .d2 L U₁).image Prod.swap := by
        intro e he
        obtain ⟨heB, hcases⟩ := Finset.mem_filter.mp he
        have hadj := (Finset.mem_filter.mp heB).2
        rcases hcases with ⟨hx_sd, hy_EY⟩ | ⟨hx_EY, hy_sd⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e.2, e.1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcov hy_EY,
              Finset.mem_compl.mpr fun h => (Finset.mem_sdiff.mp hx_sd).2 (hU₁_sub_Y h)⟩, hadj.symm⟩,
            by cases e; rfl⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcov hx_EY,
              Finset.mem_compl.mpr fun h => (Finset.mem_sdiff.mp hy_sd).2 (hU₁_sub_Y h)⟩, hadj⟩)
      calc B_cross.card ≤ (boundary .d2 L U₁).card + ((boundary .d2 L U₁).image Prod.swap).card :=
            (Finset.card_le_card hsub_cr).trans (Finset.card_union_le _ _)
        _ ≤ (boundary .d2 L U₁).card + (boundary .d2 L U₁).card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * (boundary .d2 L U₁).card := (two_mul _).symm
    have hWall_card : B_wall_good.card ≤ ∑ J ∈ goodCells, (boundary .d2 L (partCell P J)).card :=
      Finset.card_biUnion_le
    have hCut_card : B_cut.card ≤ 8 * cutZone.card := by
      let B_c1 := (cutZone ×ˢ Finset.univ).filter fun e : Sites .d2 L × Sites .d2 L => (torusGraph 2 L).Adj e.1 e.2
      have hsub_c : B_cut ⊆ B_c1 ∪ B_c1.image Prod.swap := by
        intro e he
        obtain ⟨heB, hc | hc⟩ := Finset.mem_filter.mp he
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩,
            (Finset.mem_filter.mp heB).2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e.2, e.1),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp heB).2.symm⟩, by cases e; rfl⟩)
      have hc1 : B_c1.card ≤ cutZone.card * 4 := by
        dsimp only [B_c1]; rw [Finset.card_filter, Finset.sum_product]
        calc ∑ x ∈ cutZone, ∑ y : Sites .d2 L, (if (torusGraph 2 L).Adj x y then 1 else 0)
            ≤ ∑ _x ∈ cutZone, 4 := Finset.sum_le_sum fun x _ => by
              have hdeg := torus_degLe 2 L (x : Site 2 L)
              rw [Finset.card_filter] at hdeg
              refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) hdeg
              split_ifs <;> rfl
          _ = cutZone.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      calc B_cut.card ≤ B_c1.card + (B_c1.image Prod.swap).card :=
            (Finset.card_le_card hsub_c).trans (Finset.card_union_le _ _)
        _ ≤ B_c1.card + B_c1.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ 8 * cutZone.card := by omega
    let term : Sites .d2 L × Sites .d2 L → ℝ := fun e => qf (singletMat e.1 e.2) f / 2
    have hterm_nn : ∀ e, 0 ≤ term e := fun e => by
      dsimp only [term]; rw [Crossover.qf_singletMat]; exact div_nonneg (Crossover.sngl_nonneg _ _ _) (by norm_num)
    have hterm_le : ∀ e, term e ≤ (1 / 2 : ℝ) * nsq f := fun e => by
      dsimp only [term]; rw [Crossover.qf_singletMat]; linarith [Crossover.sngl_le_nsq e.1 e.2 f]
    have hsum_u : ∀ (A₁ A₂ : Finset (Sites .d2 L × Sites .d2 L)),
        ∑ e ∈ A₁ ∪ A₂, term e ≤ ∑ e ∈ A₁, term e + ∑ e ∈ A₂, term e := fun A₁ A₂ => by
      have hu := Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := term)
      have hi : 0 ≤ ∑ e ∈ A₁ ∩ A₂, term e := Finset.sum_nonneg fun e _ => hterm_nn e
      linarith
    have hsum_card : ∀ (S : Finset (Sites .d2 L × Sites .d2 L)),
        ∑ e ∈ S, term e ≤ (1 / 2 : ℝ) * (S.card : ℝ) * nsq f := fun S => by
      calc ∑ e ∈ S, term e ≤ ∑ _e ∈ S, ((1 / 2 : ℝ) * nsq f) := Finset.sum_le_sum fun e _ => hterm_le e
        _ = (1 / 2 : ℝ) * (S.card : ℝ) * nsq f := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_good_s : ∑ e ∈ goodCells.biUnion (fun J => bonds .d2 L (partCell P J)), term e ≤
        ∑ J ∈ goodCells, singlets .d2 (partCell P J) f := by
      have hdisj_b : (goodCells : Set (CellIndex .d2 p)).PairwiseDisjoint
          (fun J => bonds .d2 L (partCell P J)) := fun J₁ h₁ J₂ h₂ hne => by
        change Disjoint _ _; rw [Finset.disjoint_left]; intro e he₁ he₂
        exact Finset.disjoint_left.mp (hgood_disj h₁ h₂ hne)
          (Finset.mem_product.mp (Finset.mem_filter.mp he₁).1).1
          (Finset.mem_product.mp (Finset.mem_filter.mp he₂).1).1
      rw [Finset.sum_biUnion hdisj_b]
      refine le_of_eq (Finset.sum_congr rfl fun J _ => ?_)
      unfold singlets; dsimp only [term]; rw [Finset.sum_div]
    have hsE : singlets .d2 E f = ∑ e ∈ bonds .d2 L E, term e := by
      unfold singlets; dsimp only [term]; rw [Finset.sum_div]
    have hsSD : singlets .d2 (E \ Z) f = ∑ e ∈ B_sdiff, term e := by
      unfold singlets; dsimp only [term]; rw [Finset.sum_div]
    have hcov_sum := Finset.sum_le_sum_of_subset_of_nonneg hbonds_cover fun e _ _ => hterm_nn e
    have h1 := hsum_u (B_sdiff ∪ B_cross ∪ B_wall_good ∪ B_cut) (goodCells.biUnion fun J => bonds .d2 L (partCell P J))
    have h2 := hsum_u (B_sdiff ∪ B_cross ∪ B_wall_good) B_cut
    have h3 := hsum_u (B_sdiff ∪ B_cross) B_wall_good
    have h4 := hsum_u B_sdiff B_cross
    have hCr : (B_cross.card : ℝ) ≤ 2 * ((boundary .d2 L U₁).card : ℝ) := by exact_mod_cast hCross_card
    have hWa : (B_wall_good.card : ℝ) ≤ ∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ) := by
      exact_mod_cast hWall_card
    have hCu : (B_cut.card : ℝ) ≤ 8 * (cutZone.card : ℝ) := by exact_mod_cast hCut_card
    have hCr' : ∑ e ∈ B_cross, term e ≤ 2 * ((boundary .d2 L U₁).card : ℝ) * nsq f :=
      (hsum_card B_cross).trans (by nlinarith [hCr, nsq_nonneg f, (Nat.cast_nonneg (boundary .d2 L U₁).card : (0 : ℝ) ≤ _)])
    have hWa' : ∑ e ∈ B_wall_good, term e ≤
        (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f :=
      (hsum_card B_wall_good).trans (by nlinarith [hWa, nsq_nonneg f])
    have hCu' : ∑ e ∈ B_cut, term e ≤ 4 * (cutZone.card : ℝ) * nsq f :=
      (hsum_card B_cut).trans (by nlinarith [hCu, nsq_nonneg f])
    have hexp : (2 * ((boundary .d2 L U₁).card : ℝ) +
          (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
          4 * (cutZone.card : ℝ)) * nsq f =
        2 * ((boundary .d2 L U₁).card : ℝ) * nsq f +
        (1 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) * nsq f +
        4 * (cutZone.card : ℝ) * nsq f := by ring
    linarith only [hsE, hsSD, hcov_sum, h1, h2, h3, h4, hCr', hWa', hCu', hsum_good_s, hexp]
  -- Assemble all error bounds
  have hcut_le := part_cutZone_card_le D hp h2lq hqL h4lL hA I S₁ S_surf hS₁ hcov hS_surf hrim hplanes P
  have hcombine :
      (∫ ω, partSpinLabelWeight P φ ω * (a_ex * (((partNoReadRegion τ P Z ω ∩ E).card : ℝ))) ∂m) ≤
      (a_ex * ((E ∩ Z).card : ℝ) * nsq f - singlets .d2 (E ∩ Z) f) +
        (((boundary .d2 L E).card : ℝ) + 3 * ((boundary .d2 L U₁).card : ℝ) +
          (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
          4 * (cutZone.card : ℝ) + 4 * τ * ((E ∩ Z).card : ℝ) + 8 * (L : ℝ)) * nsq f := by
    have hvol : a_ex * (E.card : ℝ) * nsq f =
        a_ex * ((E \ Z).card : ℝ) * nsq f + a_ex * (cutZone.card : ℝ) * nsq f +
          a_ex * (∑ J ∈ goodCells, ((partCell P J).card : ℝ)) * nsq f := by
      rw [hE_card_eq]; ring
    have hsize : (E.card:ℝ) = ((E ∩ Z).card:ℝ) + ((E \ Z).card:ℝ) := by
      exact_mod_cast (Finset.card_inter_add_card_sdiff E Z).symm
    rw [hsize] at hvol
    have hn := nsq_nonneg f
    have h₀ : 0 ≤ (((boundary .d2 L E).card : ℝ) + ((boundary .d2 L U₁).card : ℝ) + 8 * (L:ℝ)) * nsq f :=
      mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hn
    linarith only [hint_mono, hgood_sum_ex, hsing_decomp, singlets_inside E Z f, hvol, h₀]
  have herr_le :
      ((boundary .d2 L E).card : ℝ) + 3 * ((boundary .d2 L U₁).card : ℝ) +
        (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) +
        4 * (cutZone.card : ℝ) + 4 * τ * ((E ∩ Z).card : ℝ) ≤
      step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) ^ 2 * (S₁.card : ℝ) :=
      mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hsf_nn : (0 : ℝ) ≤ A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg hA (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hgood_bd' : (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) ≤
        108 * (1 / (l : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hgood_bd_sum (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 := mul_le_mul_of_nonneg_left hEY_card_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hl0.le))
      linarith only [h1, h2, show (3 / 2 : ℝ) * (8 / (l : ℝ)) * (9 * (q : ℝ) ^ 2 * (S₁.card : ℝ)) =
        108 * (1 / (l : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) by ring]
    have hτ_bd : 4 * τ * ((E ∩ Z).card : ℝ) ≤ 36 * τ * (q : ℝ) ^ 2 * (S₁.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hEY_card_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hτ)
      linarith only [this]
    have hcut_bd : 4 * (cutZone.card : ℝ) ≤
        6480 * ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        360 * A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ) := by
      have hinvq : (q : ℝ)⁻¹ * (q : ℝ) = 1 := inv_mul_cancel₀ hq0.ne'
      have h6480 : 6480 * ((l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) =
          4 * (1620 * (l : ℝ) * (q : ℝ) * (S₁.card : ℝ)) := by
        rw [div_eq_mul_inv]; linear_combination (6480 * (l : ℝ) * (q : ℝ) * (S₁.card : ℝ)) * hinvq
      have h4 := mul_le_mul_of_nonneg_left hcut_le (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h4, h6480]
    have hE_bd' : ((boundary .d2 L E).card : ℝ) ≤ 4 * (A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by
      linarith only [hE_bd_le]
    have hU₁_bd' : 3 * ((boundary .d2 L U₁).card : ℝ) ≤ 108 * (((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) := by
      linarith only [hU₁_bd_le]
    have hgood_bd'' : (3 / 2 : ℝ) * (∑ J ∈ goodCells, ((boundary .d2 L (partCell P J)).card : ℝ)) ≤
        108 * ((1 / (l : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) := by linarith only [hgood_bd']
    have hτ_bd'' : 4 * τ * ((E ∩ Z).card : ℝ) ≤ 36 * (τ * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) := by
      linarith only [hτ_bd]
    have hcut_bd'' : 4 * (cutZone.card : ℝ) ≤
        6480 * (((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        360 * (A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by linarith only [hcut_bd]
    have hnn_τ : 0 ≤ τ * ((q : ℝ) ^ 2 * (S₁.card : ℝ)) := mul_nonneg hτ hq_nn
    have hnn_l : 0 ≤ (1 / (l : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ)) :=
      mul_nonneg (div_nonneg zero_le_one hl0.le) hq_nn
    have hnn_q : 0 ≤ ((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ)) :=
      mul_nonneg (div_nonneg hl0.le hq0.le) hq_nn
    have hstep_exp : step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
          A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) =
        10000 * (τ * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        10000 * ((1 / (l : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        10000 * (((l : ℝ) / (q : ℝ)) * ((q : ℝ) ^ 2 * (S₁.card : ℝ))) +
        10000 * (A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) := by
      unfold step1ExConst2D; ring
    linarith only [hE_bd', hU₁_bd', hgood_bd'', hτ_bd'', hcut_bd'', hnn_τ, hnn_l, hnn_q, hsf_nn, hstep_exp]
  have hm := mul_le_mul_of_nonneg_right herr_le (nsq_nonneg f)
  linarith only [hcombine, hm]

/-- **Step 1 exterior exchange bound averaged uniformly over `P : PartDraw .d2 L p l`**. -/
theorem partSingleMean2D_exterior_exchange_step1_2d {q p l : ℕ} [NeZero p]
    (hL : IsEvenTorusSize L) (D : Grid .d2 L q) (hp : CellParams L p l)
    {τ A : ℝ} {u : Sites .d2 L → Kind}
    (h2lq : 2 * l ≤ q) (hqL : q ≤ L) (h4lL : 4 * l + 1 < L) (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (I : Region .d2 L) (S₁ S_surf : Finset (Sites .d2 L))
    (hS₁ : S₁ ⊆ nonVoidCubes .d2 L q u)
    (hcov : Iᶜ ∩ nonVoidZone .d2 L q u ⊆ S₁.biUnion (enlarged .d2 L q))
    (hS_surf : S_surf ⊆ corners .d2 L q)
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (f : CWave .d2 L) :
    let Z := nonVoidZone .d2 L q u
    partSingleMean2DC p l f (fun P ω =>
      exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) -
      step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
        A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f -
      8 * (L : ℝ) * nsq f ≤
    exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) * nsq f - singlets .d2 (Iᶜ ∩ Z) f := by
  intro Z
  set err := step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
    A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f + 8 * (L : ℝ) * nsq f
  have hmean := (uniformLaw (PartDraw .d2 L p l)).mean_le
    (f := fun P => ∫ ω, partSpinLabelWeight P f ω *
      (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ))
      ∂allMeasure (Sites .d2 L) (CellIndex .d2 p))
    (g := fun _ => exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) * nsq f - singlets .d2 (Iᶜ ∩ Z) f + err) fun P _ => by
    have hP := part_exterior_exchange_step1_2d hL D hp h2lq hqL h4lL hτ hA I S₁ S_surf
      hS₁ hcov hS_surf hrim hplanes P f
    dsimp only [err] at hP ⊢
    linarith only [hP]
  rw [(uniformLaw (PartDraw .d2 L p l)).mean_const] at hmean
  have hmean' : partSingleMean2DC p l f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) ≤
      exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) * nsq f - singlets .d2 (Iᶜ ∩ Z) f + err := hmean
  dsimp only [err] at hmean'
  linarith only [hmean']

/-- **Step 1 exterior exchange bound for the 50/50 two-size no-reading mixture `noReadLabelMean2DC`**,
divided by `R²` (`vol .d2 R`). -/
theorem noRead_exterior_exchange_step1_2d {q p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁]
    (hL : IsEvenTorusSize L) (D : Grid .d2 L q)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    {τ A R : ℝ} {u : Sites .d2 L → Kind}
    (h2lq : 2 * l ≤ q) (h2l₁q : 2 * l₁ ≤ q) (hqL : q ≤ L)
    (h4lL : 4 * l + 1 < L) (h4l₁L : 4 * l₁ + 1 < L)
    (hτ : 0 ≤ τ) (hA : 0 ≤ A) (hR : 0 < R)
    (I : Region .d2 L) (S₁ S_surf : Finset (Sites .d2 L))
    (hS₁ : S₁ ⊆ nonVoidCubes .d2 L q u)
    (hcov : Iᶜ ∩ nonVoidZone .d2 L q u ⊆ S₁.biUnion (enlarged .d2 L q))
    (hS_surf : S_surf ⊆ corners .d2 L q)
    (hrim : ∀ x ∈ rim .d2 I ∪ rim .d2 Iᶜ, siteCorner q x ∈ S_surf)
    (hplanes : ∀ z ∈ S_surf, ∀ j, ((planes .d2 I (cube q z) j).card : ℝ) ≤ A)
    (f : CWave .d2 L) :
    let Z := nonVoidZone .d2 L q u
    let s₁ := (q : ℝ) / R
    noReadLabelMean2DC p p₁ l l₁ f (fun o =>
      exchangeDensity 2 * (((outcomeRegion τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2) -
      step1ExConst2D *
        ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f -
      (8 * (L : ℝ) / R ^ 2) * nsq f ≤
    exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq f - singlets .d2 (Iᶜ ∩ Z) f / R ^ 2 := by
  intro Z s₁
  have h1 := partSingleMean2D_exterior_exchange_step1_2d hL D hp h2lq hqL h4lL hτ hA
    I S₁ S_surf hS₁ hcov hS_surf hrim hplanes f
  have h2 := partSingleMean2D_exterior_exchange_step1_2d hL D hp₁ h2l₁q hqL h4l₁L hτ hA
    I S₁ S_surf hS₁ hcov hS_surf hrim hplanes f
  have hscale : ∀ (p' l' : ℕ) [NeZero p'],
      partSingleMean2DC p' l' f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2) =
      partSingleMean2DC p' l' f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2 := by
    intro p' l' _
    unfold partSingleMean2DC Law.mean
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ => ?_
    have heq : (fun ω => partSpinLabelWeight P f ω *
        (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ) / R ^ 2)) =
        fun ω => (1 / R ^ 2) * (partSpinLabelWeight P f ω *
          (exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ))) := by
      funext ω; ring
    dsimp only
    rw [heq, integral_const_mul]; ring
  unfold noReadLabelMean2DC outcomeRegion
  rw [hscale p l, hscale p₁ l₁]
  have h1d := div_le_div_of_nonneg_right h1 (sq_nonneg R)
  have h2d := div_le_div_of_nonneg_right h2 (sq_nonneg R)
  have havg : (1 / 2 : ℝ) * (partSingleMean2DC p l f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2) +
      (1 / 2 : ℝ) * (partSingleMean2DC p₁ l₁ f (fun P ω =>
        exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2) -
      step1ExConst2D *
        ((τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f -
      (8 * (L : ℝ) / R ^ 2) * nsq f ≤
      exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq f - singlets .d2 (Iᶜ ∩ Z) f / R ^ 2 := by
    have hR2 : R ^ 2 ≠ 0 := by positivity
    have hrew1 : ((q : ℝ) ^ 2 * (S₁.card : ℝ)) / R ^ 2 = s₁ ^ 2 * (S₁.card : ℝ) := by
      dsimp only [s₁]; field_simp [hR.ne']
    have hrew2 : ∀ r : ℝ, (A * r * (q : ℝ) * (S_surf.card : ℝ)) / R ^ 2 =
        A * (r / R) * s₁ * (S_surf.card : ℝ) := fun r => by
      dsimp only [s₁]; field_simp [hR.ne']
    have h1' : partSingleMean2DC p l f (fun P ω =>
          exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2 -
        step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f - (8 * (L : ℝ) / R ^ 2) * nsq f ≤
        exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq f - singlets .d2 (Iᶜ ∩ Z) f / R ^ 2 := by
      have ha : (step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
          A * (l : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f) / R ^ 2 =
          step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by
        dsimp only [s₁]; field_simp [hR.ne']
      have hb : (8 * (L : ℝ) * nsq f) / R ^ 2 = (8 * (L : ℝ) / R ^ 2) * nsq f := by ring
      have hc : (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) * nsq f) / R ^ 2 =
          exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq f := by ring
      rw [sub_div, sub_div, sub_div, ha, hb, hc] at h1d
      exact h1d
    have h2' : partSingleMean2DC p₁ l₁ f (fun P ω =>
          exchangeDensity 2 * (((partNoReadRegion τ P Z ω) ∩ Iᶜ).card : ℝ)) / R ^ 2 -
        step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l₁ : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f - (8 * (L : ℝ) / R ^ 2) * nsq f ≤
        exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq f - singlets .d2 (Iᶜ ∩ Z) f / R ^ 2 := by
      have ha : (step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * (q : ℝ) ^ 2 * (S₁.card : ℝ) +
          A * (l₁ : ℝ) * (q : ℝ) * (S_surf.card : ℝ)) * nsq f) / R ^ 2 =
          step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l₁ : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by
        dsimp only [s₁]; field_simp [hR.ne']
      have hb : (8 * (L : ℝ) * nsq f) / R ^ 2 = (8 * (L : ℝ) / R ^ 2) * nsq f := by ring
      have hc : (exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) * nsq f) / R ^ 2 =
          exchangeDensity 2 * ((Iᶜ ∩ Z).card : ℝ) / R ^ 2 * nsq f := by ring
      rw [sub_div, sub_div, sub_div, ha, hb, hc] at h2d
      exact h2d
    have halg : (1 / 2 : ℝ) * (step1ExConst2D * ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f) +
        (1 / 2 : ℝ) * (step1ExConst2D * ((τ + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) * s₁ ^ 2 * (S₁.card : ℝ) +
          A * ((l₁ : ℝ) / R) * s₁ * (S_surf.card : ℝ)) * nsq f) =
        step1ExConst2D *
          ((τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
            s₁ ^ 2 * (S₁.card : ℝ) +
            (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by ring
    linarith only [h1', h2', halg]
  have hmon :
      step1ExConst2D *
        ((τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f ≤
      step1ExConst2D *
        ((τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ)) * nsq f := by
    have hnn1 : 0 ≤ (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
        (s₁ ^ 2 * (S₁.card : ℝ)) := by positivity
    have hnn2 : 0 ≤ A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ) := by positivity
    have hinner :
        (τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          (1 / 2 : ℝ) * A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ) ≤
        (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
          s₁ ^ 2 * (S₁.card : ℝ) +
          A * (((l : ℝ) + (l₁ : ℝ)) / R) * s₁ * (S_surf.card : ℝ) := by
      have heq1 : (τ + (1 / 2 : ℝ) * (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ))) *
            s₁ ^ 2 * (S₁.card : ℝ) =
          τ * (s₁ ^ 2 * (S₁.card : ℝ)) +
            (1 / 2 : ℝ) * ((1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              (s₁ ^ 2 * (S₁.card : ℝ))) := by ring
      have heq2 : (τ + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
            s₁ ^ 2 * (S₁.card : ℝ) =
          τ * (s₁ ^ 2 * (S₁.card : ℝ)) +
            (1 / (l : ℝ) + (l : ℝ) / (q : ℝ) + 1 / (l₁ : ℝ) + (l₁ : ℝ) / (q : ℝ)) *
              (s₁ ^ 2 * (S₁.card : ℝ)) := by ring
      linarith only [heq1, heq2, hnn1, hnn2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinner step1ExConst2D_pos.le) (nsq_nonneg f)
  linarith only [havg, hmon]

end SquareTJ.PlanarZ
