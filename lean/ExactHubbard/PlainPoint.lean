-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlainConditional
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

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open WeakExchange WeakExchange.CellSurface WeakExchange.JointState WeakExchange.ReadingMatch
open WeakExchange.ReadingMatch.Plain SquareTJ SquareTJ.Statements2D
open SquareTJ.NoReadLaw2D
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder Classical
namespace PlanarCost
variable {L p l q n : ℕ} [NeZero L] [NeZero p] {R w τ η θ : ℝ} {f : Family (Fin n) L}
    {P : PartDraw .d2 L p l} {I : Region .d2 L}

open SquareTJ.Wide.SingleLocal HotCubes

def fullCellMean (P : PartDraw .d2 L p l) (f : Family (Fin n) L) (τ : ℝ)
    (G : Pair .d2 L → Region .d2 L → ℝ) :=
  ∫ ω, mass P f ω * G (raw P f ω) (partNoReadRegion τ P Finset.univ ω)
    ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)

def badAt (K : Cells .d2 L R w) (τ η : ℝ) (P : PartDraw .d2 L p l)
    (f : Family (Fin n) L) (z : Sites .d2 L) :=
  fullCellMean P f τ (fun r Ω => if r.badAt Ω R η (K.large z) then 1 + r.localTrace (K.large z) else 0)

def emptyAt (K : Cells .d2 L R w) (τ η : ℝ) (P : PartDraw .d2 L p l)
    (f : Family (Fin n) L) (z : Sites .d2 L) :=
  fullCellMean P f τ (fun r Ω => if r.emptyAt Ω R η (K.large z) then 1 else 0)

lemma full_integral (hp : CellParams L p l) (hl : 2*l ≤ L) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Family (Fin n) L) (τ : ℝ) (G : Pair .d2 L → Region .d2 L → ℝ) :
    let M := spinOnly hp hl P I f
    (∫ σ : M.FullLabel, M.fullWeight σ * G (raw P f σ.2)
      (partNoReadRegion τ P Finset.univ σ.2) ∂M.fullMeasure) = fullCellMean P f τ G := by
  intro M
  have hw (σ : M.FullLabel) : M.fullWeight σ = mass P f σ.2 := full_weight hp hl P I f σ
  simp_rw [hw]
  let H := fun ω => mass P f ω * G (raw P f ω) (partNoReadRegion τ P Finset.univ ω)
  have h1 : (Measure.count : Measure (M.P₀ → ZMod M.N)).real Set.univ = 1 := by
    change (Measure.count : Measure (↥(∅ : Finset (Region .d2 L)) → ZMod M.N)).real Set.univ = 1
    simp [measureReal_def,Measure.count_univ,ENat.card_eq_coe_fintype_card]
  refine (integral_fun_snd (μ := (Measure.count : Measure (M.P₀ → ZMod M.N)))
    (ν := allMeasure (Sites .d2 L) (CellIndex .d2 p)) H).trans ?_
  rw [h1,one_smul]
  rfl

set_option maxHeartbeats 1900000 in
theorem per_draw (K : Cells .d2 L R w) (hw : 1 ≤ w) (hR : 1 ≤ R)
    (hL : 80*w*R ≤ (L:ℝ)) (hq : 40*w*R ≤ (q:ℝ))
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hi : I.Nonempty) (hc : ∀ j, partCell P j ⊆ I ∨ partCell P j ⊆ Iᶜ)
    (hEc : ThickBoxes .d2 q Iᶜ) (hη'0 : 0 < θ) (hη'1 : 2*θ < rhoStarConst .d2)
    (hη0 : 0 < η) (hη_le : η ≤ cellsEta0 .d2 w θ)
    (hf : nsq f = 1) (τ : ℝ) (z_Q : Sites .d2 L) :
    drawBad p l q K θ P I f z_Q ≤ cellsTypesConst .d2 w η *
      ∑ z ∈ cubeActiveCells K q I z_Q, badAt K τ η P f z ∧
    drawEmpty p l q K θ P I f z_Q ≤ w^(Dim.d2.toNat-1) *
      ∑ z ∈ cubeEmptyShellCells K q I z_Q,
        (2*emptyAt K τ η P f z + cellsTypesConst .d2 w η*badAt K τ η P f z) := by
  have hok : DrawOK p l P I f := ⟨hp,hl,hi,hc,hf⟩
  let M_snap := spinOnly hp hl P I f
  have hE_eq : M_snap.E = Iᶜ := ext_region hp hl P I hc
  have hThick : ThickBoxes .d2 q M_snap.E := hE_eq ▸ hEc
  have hside := integral_noRead (partition hp hl P I) (tag_bijective hp hl P I)
    (SquareTJ.WideStrip2D.exteriorBoxesOfPartDraw hp hl P hi hc)
    (ext_region hp hl P I hc) (ext_family hp hl P I hi hc) (by norm_num : (0:ℝ)<1)
    hf
  have hB_eq := hside (fun a => badSample K θ q I a z_Q)
  have hV_eq := hside (fun a => emptySample K θ q I a z_Q)
  have hint_loc_bad : ∀ z_K : Sites .d2 L,
      Integrable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eBad R θ Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)) M_snap.locMeasure := by
    intro z_K
    have hm : Measurable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eBad R θ Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)) :=
      M_snap.measurable_locWeight.mul
        (Measurable.ite (M_snap.measurablePairFamily_loc.measurableSet_eBad R θ Iᶜ (K.large z_K))
          (measurable_const.add
            (M_snap.measurablePairFamily_loc.measurable_localTrace (K.large z_K ∩ Iᶜ)))
          measurable_const)
    refine (M_snap.integral_locWeight.1.const_mul (1 + ((K.large z_K ∩ Iᶜ).card : ℝ))).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ' => ?_)
    rw [norm_mul, Real.norm_of_nonneg (M_snap.locWeight_nonneg σ'), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (M_snap.locWeight_nonneg σ')
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one ((M_snap.locPair σ').localTrace_nonneg _))]
      linarith [(M_snap.locPair σ').localTrace_le_card (K.large z_K ∩ Iᶜ)]
    · rw [norm_zero]
      exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hint_loc_emp : ∀ z_K : Sites .d2 L,
      Integrable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eEmpty θ Iᶜ (K.large z_K) then (1 : ℝ) else 0))
        M_snap.locMeasure := by
    intro z_K
    have hm : Measurable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eEmpty θ Iᶜ (K.large z_K) then (1 : ℝ) else 0)) :=
      M_snap.measurable_locWeight.mul
        (Measurable.ite (M_snap.measurablePairFamily_loc.measurableSet_eEmpty θ Iᶜ (K.large z_K))
          measurable_const measurable_const)
    refine M_snap.integral_locWeight.1.mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' => ?_)
    rw [norm_mul, Real.norm_of_nonneg (M_snap.locWeight_nonneg σ')]
    split_ifs
    · rw [norm_one, mul_one]
    · rw [norm_zero, mul_zero]; exact M_snap.locWeight_nonneg σ'
  refine ⟨?_, ?_⟩
  · unfold drawBad
    rw [dite_eq_left hok]
    refine hB_eq.trans_le ?_
    change (∫ σ', M_snap.locWeight σ' *
        (∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q,
          if (M_snap.locPair σ').eBad R θ Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)
        ∂M_snap.locMeasure) ≤ _
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun z_K _ => hint_loc_bad z_K]
    refine Finset.sum_le_sum fun z_K hz_K => ?_
    obtain ⟨_, x, hxinter, hxI, _⟩ := Finset.mem_filter.mp hz_K
    have hmeet : (K.box z_K ∩ M_snap.E).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxinter).1,
        hE_eq.symm ▸ Finset.mem_compl.mpr hxI⟩⟩
    have h12 := (lemma_12_1_cells K hw hR hL hq hThick hmeet (spin_conditional hp hl P I f τ (K.large z_K))
      hη'0 hη'1 hη0 hη_le).1
    rw [hE_eq] at h12
    have htr := full_integral hp hl P I f τ
      (fun p Ω => if p.badAt Ω R η (K.large z_K) then 1 + p.localTrace (K.large z_K) else 0)
    exact h12.trans_eq (congrArg (cellsTypesConst .d2 w η * ·) htr)
  · unfold drawEmpty
    rw [dite_eq_left hok]
    refine hV_eq.trans_le ?_
    change (∫ σ', M_snap.locWeight σ' *
        (w ^ (Dim.d2.toNat - 1) *
          (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
            (M_snap.locPair σ').eEmpty θ Iᶜ (K.large z_K)).card : ℝ))
        ∂M_snap.locMeasure) ≤ _
    have hcard_rw : ∀ p : Pair .d2 L,
        w ^ (Dim.d2.toNat - 1) *
          (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
            p.eEmpty θ Iᶜ (K.large z_K)).card : ℝ) =
        w ^ (Dim.d2.toNat - 1) *
          ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
            if p.eEmpty θ Iᶜ (K.large z_K) then (1 : ℝ) else 0 := fun p => by
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun z_K _ => by
        split_ifs
        · exact Nat.cast_one
        · exact Nat.cast_zero
    have hlhs_rw :
        (∫ σ', M_snap.locWeight σ' *
          (w ^ (Dim.d2.toNat - 1) *
            (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
              (M_snap.locPair σ').eEmpty θ Iᶜ (K.large z_K)).card : ℝ)) ∂M_snap.locMeasure) =
        w ^ (Dim.d2.toNat - 1) *
          ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
            ∫ σ', M_snap.locWeight σ' *
              (if (M_snap.locPair σ').eEmpty θ Iᶜ (K.large z_K) then (1 : ℝ) else 0)
              ∂M_snap.locMeasure := by
      simp_rw [hcard_rw, ← mul_assoc, mul_comm (M_snap.locWeight _) (w ^ (Dim.d2.toNat - 1)), mul_assoc]
      rw [integral_const_mul]
      congr 1
      simp_rw [Finset.mul_sum]
      exact integral_finsetSum _ fun z_K _ => hint_loc_emp z_K
    rw [hlhs_rw]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z_K hz_K => ?_)
      (pow_nonneg (by linarith) _)
    obtain ⟨_, x, hxinter, hxI, _⟩ := Finset.mem_filter.mp hz_K
    have hmeet : (K.box z_K ∩ M_snap.E).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxinter).1,
        hE_eq.symm ▸ Finset.mem_compl.mpr hxI⟩⟩
    have h12 := (lemma_12_1_cells K hw hR hL hq hThick hmeet (spin_conditional hp hl P I f τ (K.large z_K))
      hη'0 hη'1 hη0 hη_le).2
    rw [hE_eq] at h12
    have htr_emp := full_integral hp hl P I f τ
      (fun p Ω => if p.emptyAt Ω R η (K.large z_K) then 1 else 0)
    have htr_bad := full_integral hp hl P I f τ
      (fun p Ω => if p.badAt Ω R η (K.large z_K) then 1 + p.localTrace (K.large z_K) else 0)
    refine h12.trans_eq ?_
    exact congrArg₂ (· + ·) (congrArg (2 * ·) htr_emp) (congrArg (cellsTypesConst .d2 w η * ·) htr_bad)


end PlanarCost

end ExactHubbard.Coherent
