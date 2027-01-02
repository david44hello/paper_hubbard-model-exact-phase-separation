-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinLabels
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.ReadingMatch.Restricted

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesThinSurface {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))
variable {d : Dim} {L m l : ℕ} [NeZero L]
variable {W : Region d L} {τ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

variable (T : Finset (Region d L))

theorem snappedReadCells_full_eq_partReadCells {τ : ℝ} (hτ : 0 < τ)
    {κ : Type} [Fintype κ] (ψ : κ → Amp (Sites d L))
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l) :
    let M_snap := (restrict (snappedReadCells hp O v ϖ) T).setup hτ ψ
    let M_part := (restrict (partReadCells hp ϖ) T).setup hτ ψ
    M_snap.fullMeasure = M_part.fullMeasure ∧
    M_snap.fullOmega = M_part.fullOmega ∧
    M_snap.postRead = M_part.postRead ∧
    M_snap.fullAmp = M_part.fullAmp ∧
    M_snap.fullWeight = M_part.fullWeight ∧
    M_snap.fullPair = M_part.fullPair := by
  dsimp only
  let M_snap := (restrict (snappedReadCells hp O v ϖ) T).setup hτ ψ
  let M_part := (restrict (partReadCells hp ϖ) T).setup hτ ψ
  have hpost : M_snap.postRead = M_part.postRead := by
    funext s r
    apply WithLp.ofLp_injective
    have h1 := (restrict (snappedReadCells hp O v ϖ) T).postRead_eq hτ ψ s r
    have h2 := (restrict (partReadCells hp ϖ) T).postRead_eq hτ ψ s r
    exact h1.trans h2.symm
  have hamp : M_snap.fullAmp = M_part.fullAmp := by
    funext σ r X
    change fullHoleAmp (partCellIdx hp ϖ) σ.2 (M_snap.postRead σ.1 r) X =
      fullHoleAmp (partCellIdx hp ϖ) σ.2 (M_part.postRead σ.1 r) X
    rw [hpost]
  have hwt : M_snap.fullWeight = M_part.fullWeight :=
    funext fun σ => congrArg holeWeight (congrFun hamp σ)
  have hpair : M_snap.fullPair = M_part.fullPair :=
    funext fun σ =>
      congrArg (pauliPair (stdSign (Sites d L)) Finset.univ
        (M_part.fullSpinor σ.2) (M_part.fullSpinor_unit σ.2)) (congrFun hamp σ)
  exact ⟨rfl, rfl, hpost, hamp, hwt, hpair⟩

/-- Integral transfer of any complete-label observable `(Pair, Ω) ↦ ℝ` from
`(restrict (snappedReadCells hp O v ϖ) T).setup hτ ψ` to the surface-independent
`(restrict (partReadCells hp ϖ) T).setup hτ ψ`. -/
theorem snappedReadCells_full_integral_eq {τ : ℝ} (hτ : 0 < τ)
    {κ : Type} [Fintype κ] (ψ : κ → Amp (Sites d L))
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (F : Pair d L → Region d L → ℝ) :
    let M_snap := (restrict (snappedReadCells hp O v ϖ) T).setup hτ ψ
    let M_part := (restrict (partReadCells hp ϖ) T).setup hτ ψ
    (∫ σ : M_snap.FullLabel, M_snap.fullWeight σ *
        F (M_snap.fullPair σ) (M_snap.fullOmega σ.1) ∂M_snap.fullMeasure) =
      ∫ σ : M_part.FullLabel, M_part.fullWeight σ *
        F (M_part.fullPair σ) (M_part.fullOmega σ.1) ∂M_part.fullMeasure := by
  dsimp only
  obtain ⟨hmeas, hom, _, _, hwt, hpair⟩ :=
    snappedReadCells_full_eq_partReadCells T hτ ψ hp O v ϖ
  exact congrArg₂ (fun (μ : Measure ((restrict (partReadCells hp ϖ) T).setup hτ ψ).FullLabel)
      (g : ((restrict (partReadCells hp ϖ) T).setup hτ ψ).FullLabel → ℝ) => ∫ σ, g σ ∂μ)
    hmeas (funext fun σ => by rw [hwt, hpair, hom])


theorem snapped_cubeB_cubeV_eq_loc
    {R w τ η' : ℝ} (hτ : 0 < τ) (K : Cells d L R w) (q : ℕ)
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (hi : (Geometry.snappedSurface m l O v ϖ).Nonempty)
    {κ : Type} [Fintype κ] {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (z_Q : Sites d L) :
    let I := Geometry.snappedSurface m l O v ϖ
    let B_ext := JointState.ExteriorBoxes.snapped hp O v ϖ hi
    let s_side := thinSide B_ext T τ hf
    let ν := JointState.readMeasure I τ (selection B_ext.family T) ↥B_ext.family
    let M := (restrict (snappedReadCells hp O v ϖ) T).setup hτ (JointState.coordAmp f)
    HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q =
      HotCubes.cubeB M.locMeasure M.locWeight K η' q I M.locPair z_Q ∧
    HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q =
      HotCubes.cubeV M.locMeasure M.locWeight K η' q I M.locPair z_Q := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact integral_side_eq_locMeasure T (snappedReadCells hp O v ϖ)
      (snappedReadCells_tag_bijective hp O v ϖ)
      (JointState.ExteriorBoxes.snapped hp O v ϖ hi)
      (snappedReadCells_extRegion_eq hp O v ϖ)
      (snappedReadCells_filter_eq_snapped_family hp O v ϖ hi)
      hτ hf (fun p => HotCubes.badSample K η' q (Geometry.snappedSurface m l O v ϖ) p z_Q)
  · exact integral_side_eq_locMeasure T (snappedReadCells hp O v ϖ)
      (snappedReadCells_tag_bijective hp O v ϖ)
      (JointState.ExteriorBoxes.snapped hp O v ϖ hi)
      (snappedReadCells_extRegion_eq hp O v ϖ)
      (snappedReadCells_filter_eq_snapped_family hp O v ϖ hi)
      hτ hf (fun p => HotCubes.emptySample K η' q (Geometry.snappedSurface m l O v ϖ) p z_Q)

/-- **Per-draw comparison for `JointSnapped` collar observables `cubeB` and `cubeV`**:
bounds `HotCubes.cubeB` and `HotCubes.cubeV` of the `JointSnapped` exterior measurement on
`I = snappedSurface m l O v ϖ` directly in terms of the surface-independent complete-partition
smooth observables of `M_part = (restrict (partReadCells hp ϖ) T).setup hτ (JointState.coordAmp f)` summed
over `HotCubes.cubeActiveCells K q I z_Q` and `HotCubes.cubeEmptyShellCells K q I z_Q`. -/
theorem snapped_cubeB_cubeV_le_partReadCells
    {R w τ η η' : ℝ} (K : Cells d L R w) {q : ℕ}
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hL : 80 * w * R ≤ (L : ℝ)) (hq : 40 * w * R ≤ (q : ℝ))
    (hp : Geometry.ValidCellParams L m l)
    (O : Region d L) (v : Sites d L) (ϖ : Geometry.PartSample d.toNat L m l)
    (hi : (Geometry.snappedSurface m l O v ϖ).Nonempty)
    (hEc : ThickBoxes d q (Geometry.snappedSurface m l O v ϖ)ᶜ)
    (hτ : 0 < τ)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (hη_le : η ≤ cellsEta0 d w η')
    {κ : Type} [Fintype κ] {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (z_Q : Sites d L) :
    open Classical in
    let I := Geometry.snappedSurface m l O v ϖ
    let B_ext := JointState.ExteriorBoxes.snapped hp O v ϖ hi
    let s_side := thinSide B_ext T τ hf
    let ν := JointState.readMeasure I τ (selection B_ext.family T) ↥B_ext.family
    let M_part := (restrict (partReadCells hp ϖ) T).setup hτ (JointState.coordAmp f)
    HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q ≤
      cellsTypesConst d w η *
        ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q,
          (∫ σ : M_part.FullLabel, M_part.fullWeight σ *
            (if (M_part.fullPair σ).badAt (M_part.fullOmega σ.1) R η (K.large z_K) then
              1 + (M_part.fullPair σ).localTrace (K.large z_K) else 0)
            ∂M_part.fullMeasure) ∧
    HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q ≤
      w ^ (d.toNat - 1) *
        ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
          (2 * (∫ σ : M_part.FullLabel, M_part.fullWeight σ *
              (if (M_part.fullPair σ).emptyAt (M_part.fullOmega σ.1) R η (K.large z_K) then
                1 else 0) ∂M_part.fullMeasure) +
            cellsTypesConst d w η *
              (∫ σ : M_part.FullLabel, M_part.fullWeight σ *
                (if (M_part.fullPair σ).badAt (M_part.fullOmega σ.1) R η (K.large z_K) then
                  1 + (M_part.fullPair σ).localTrace (K.large z_K) else 0)
                ∂M_part.fullMeasure)) := by
  classical
  dsimp only
  let I := Geometry.snappedSurface m l O v ϖ
  let M_part := (restrict (partReadCells hp ϖ) T).setup hτ (JointState.coordAmp f)
  let M_snap := (restrict (snappedReadCells hp O v ϖ) T).setup hτ (JointState.coordAmp f)
  have hE_eq : M_snap.E = Iᶜ := snappedReadCells_extRegion_eq hp O v ϖ
  have hThick : ThickBoxes d q M_snap.E := hE_eq ▸ hEc
  obtain ⟨hB_eq, hV_eq⟩ := snapped_cubeB_cubeV_eq_loc T hτ K q hp O v ϖ hi hf z_Q
  have hint_loc_bad : ∀ z_K : Sites d L,
      Integrable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)) M_snap.locMeasure := by
    intro z_K
    have hm : Measurable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)) :=
      M_snap.measurable_locWeight.mul
        (Measurable.ite (M_snap.measurablePairFamily_loc.measurableSet_eBad R η' Iᶜ (K.large z_K))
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
  have hint_loc_emp : ∀ z_K : Sites d L,
      Integrable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0))
        M_snap.locMeasure := by
    intro z_K
    have hm : Measurable (fun σ' : M_snap.LocLabel =>
        M_snap.locWeight σ' *
          (if (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0)) :=
      M_snap.measurable_locWeight.mul
        (Measurable.ite (M_snap.measurablePairFamily_loc.measurableSet_eEmpty η' Iᶜ (K.large z_K))
          measurable_const measurable_const)
    refine M_snap.integral_locWeight.1.mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' => ?_)
    rw [norm_mul, Real.norm_of_nonneg (M_snap.locWeight_nonneg σ')]
    split_ifs
    · rw [norm_one, mul_one]
    · rw [norm_zero, mul_zero]; exact M_snap.locWeight_nonneg σ'
  refine ⟨?_, ?_⟩
  · rw [hB_eq]
    change (∫ σ', M_snap.locWeight σ' *
        (∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q,
          if (M_snap.locPair σ').eBad R η' Iᶜ (K.large z_K) then
            1 + (M_snap.locPair σ').localTrace (K.large z_K ∩ Iᶜ) else 0)
        ∂M_snap.locMeasure) ≤ _
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun z_K _ => hint_loc_bad z_K]
    refine Finset.sum_le_sum fun z_K hz_K => ?_
    obtain ⟨_, x, hxinter, hxI, _⟩ := Finset.mem_filter.mp hz_K
    have hmeet : (K.box z_K ∩ M_snap.E).Nonempty :=
      ⟨x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxinter).1,
        hE_eq.symm ▸ Finset.mem_compl.mpr hxI⟩⟩
    have h12 := (lemma_12_1_spin_measurement_cells M_snap K hw hR hL hq hThick hmeet
      hη'0 hη'1 hη0 hη_le).1
    rw [hE_eq] at h12
    have htr := snappedReadCells_full_integral_eq T hτ (JointState.coordAmp f) hp O v ϖ
      (fun p Ω => if p.badAt Ω R η (K.large z_K) then 1 + p.localTrace (K.large z_K) else 0)
    exact h12.trans_eq (congrArg (cellsTypesConst d w η * ·) htr)
  · rw [hV_eq]
    change (∫ σ', M_snap.locWeight σ' *
        (w ^ (d.toNat - 1) *
          (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
            (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K)).card : ℝ))
        ∂M_snap.locMeasure) ≤ _
    have hcard_rw : ∀ p : Pair d L,
        w ^ (d.toNat - 1) *
          (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
            p.eEmpty η' Iᶜ (K.large z_K)).card : ℝ) =
        w ^ (d.toNat - 1) *
          ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
            if p.eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0 := fun p => by
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun z_K _ => by
        split_ifs
        · exact Nat.cast_one
        · exact Nat.cast_zero
    have hlhs_rw :
        (∫ σ', M_snap.locWeight σ' *
          (w ^ (d.toNat - 1) *
            (((HotCubes.cubeEmptyShellCells K q I z_Q).filter fun z_K =>
              (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K)).card : ℝ)) ∂M_snap.locMeasure) =
        w ^ (d.toNat - 1) *
          ∑ z_K ∈ HotCubes.cubeEmptyShellCells K q I z_Q,
            ∫ σ', M_snap.locWeight σ' *
              (if (M_snap.locPair σ').eEmpty η' Iᶜ (K.large z_K) then (1 : ℝ) else 0)
              ∂M_snap.locMeasure := by
      simp_rw [hcard_rw, ← mul_assoc, mul_comm (M_snap.locWeight _) (w ^ (d.toNat - 1)), mul_assoc]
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
    have h12 := (lemma_12_1_spin_measurement_cells M_snap K hw hR hL hq hThick hmeet
      hη'0 hη'1 hη0 hη_le).2
    rw [hE_eq] at h12
    have htr_emp := snappedReadCells_full_integral_eq T hτ (JointState.coordAmp f) hp O v ϖ
      (fun p Ω => if p.emptyAt Ω R η (K.large z_K) then 1 else 0)
    have htr_bad := snappedReadCells_full_integral_eq T hτ (JointState.coordAmp f) hp O v ϖ
      (fun p Ω => if p.badAt Ω R η (K.large z_K) then 1 + p.localTrace (K.large z_K) else 0)
    refine h12.trans_eq ?_
    rw [htr_emp, htr_bad]

end WeakExchange.ReadingMatch.Restricted
