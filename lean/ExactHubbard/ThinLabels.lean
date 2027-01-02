-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ReadingMatchBridge
import all WeakExchange.ReadingMatchBridge
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.ReadingMatch.Restricted

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

local instance instDecidableEqSitesBridge {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))
variable {d : Dim} {L m l : ℕ} [NeZero L]
variable {W : Region d L} {τ : ℝ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def selection (P T : Finset (Region d L)) := P.filter (· ∈ T)

abbrev restrict (A : SpinMeasurementSetup.ReadCells d L ι) (T : Finset (Region d L)) :
    SpinMeasurementSetup.ReadCells d L ι where
  cell := A.cell
  extCells := A.extCells
  P := selection A.P T
  tag := A.tag
  fiber D h := A.fiber D (Finset.mem_filter.mp h).1

lemma family_restrict (A : SpinMeasurementSetup.ReadCells d L ι)
    (B : JointState.ExteriorBoxes l W) (T : Finset (Region d L))
    (h : B.family = A.P.filter fun D => A.tag D ∈ A.extCells) :
    selection B.family T = (restrict A T).P.filter fun D => A.tag D ∈ A.extCells := by
  ext D
  simp only [h,selection,restrict,Finset.mem_filter]
  tauto

/-- Keep the exterior spin index on every box, restricting only the spectral readings. -/
abbrev thinSide (B : JointState.ExteriorBoxes l W) (T : Finset (Region d L)) (τ : ℝ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1) :
    JointState.Side W τ (selection B.family T) ↥B.family κ where
  nonempty := B.nonempty
  outside D h := B.outside D (Finset.mem_filter.mp h).1
  disjoint := fun _ hd _ he hne => B.disjoint (Finset.mem_filter.mp hd).1
    (Finset.mem_filter.mp he).1 hne
  cell := B.index
  wave := f
  unit := hf
  g := fun _ _ => 0
  gp := fun _ _ => 0
  bound := fun _ _ => ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  meas := fun _ => ⟨measurable_const,measurable_const⟩

variable (T : Finset (Region d L))
set_option maxHeartbeats 1800000

def embedLocLabel (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    (ω : JointState.ReadSpace W τ (selection B_ext.family T) ↥B_ext.family) :
    ((restrict A T).setup hτ ψ).LocLabel :=
  ((Reading.readSideEquiv τ (restrict A T).P (fun D => A.tag D ∈ A.extCells)).symm
      (castReadOutcome (family_restrict A B_ext T hfam) ω.1),
   fun c => embedCellLabel Wᶜ (ω.2 ((extFamilyEquiv A htag B_ext hfam).symm c)))

private lemma measurableEmbedding_and_map_embedLocLabel
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ) (ψ : κ → Amp (Sites d L)) :
    let M := (restrict A T).setup hτ ψ
    let Φ := embedLocLabel T A htag B_ext hfam hτ ψ
    MeasurableEmbedding Φ ∧
      Set.range Φ = {σ' : M.LocLabel | ∀ c : M.CellsE, (σ'.2 c).2 ⊆ Wᶜ} ∧
      (JointState.readMeasure W τ (selection B_ext.family T) ↥B_ext.family).map Φ =
        M.locMeasure.restrict (Set.range Φ) := by
  dsimp only
  let M := (restrict A T).setup hτ ψ
  let Φ := embedLocLabel T A htag B_ext hfam hτ ψ
  let eR : Reading.ReadOutcome d L τ (selection B_ext.family T) ≃ (M.ReadE → ZMod M.N) :=
    (castReadOutcome (family_restrict A B_ext T hfam)).trans
      (Reading.readSideEquiv τ (restrict A T).P (fun D => A.tag D ∈ A.extCells)).symm
  let eC : ↥B_ext.family ≃ M.CellsE := extFamilyEquiv A htag B_ext hfam
  let Ψ : M.LocLabel → JointState.ReadSpace W τ (selection B_ext.family T) ↥B_ext.family :=
    fun σ' => (eR.symm σ'.1, fun D => retractCellLabel Wᶜ (σ'.2 (eC D)))
  have hm_map_sub :
      Measurable (Finset.map ⟨Subtype.val, Subtype.val_injective⟩ :
        Finset ↥Wᶜ → Finset (Sites d L)) :=
    measurable_of_countable _
  have hm_filt_sub :
      Measurable (fun B : Finset (Sites d L) => Finset.univ.filter fun y : ↥Wᶜ => y.1 ∈ B) :=
    measurable_of_countable _
  have hm_emb : Measurable (embedCellLabel Wᶜ) :=
    measurable_fst.prodMk (hm_map_sub.comp measurable_snd)
  have hm_ret : Measurable (retractCellLabel Wᶜ) :=
    measurable_fst.prodMk (hm_filt_sub.comp measurable_snd)
  have hm_eR : Measurable eR := measurable_of_countable _
  have hm_eR_symm : Measurable eR.symm := measurable_of_countable _
  let Φ₂ : (↥B_ext.family → Spin.Label ↥Wᶜ) → (M.CellsE → Spin.Label (Sites d L)) :=
    fun ω₂ c => embedCellLabel Wᶜ (ω₂ (eC.symm c))
  let Ψ₂ : (M.CellsE → Spin.Label (Sites d L)) → (↥B_ext.family → Spin.Label ↥Wᶜ) :=
    fun ω' D => retractCellLabel Wᶜ (ω' (eC D))
  have hm_Φ₂ : Measurable Φ₂ :=
    Measurable.of_eval fun c => hm_emb.comp (measurable_pi_apply (eC.symm c))
  have hm_Ψ₂ : Measurable Ψ₂ :=
    Measurable.of_eval fun D => hm_ret.comp (measurable_pi_apply (eC D))
  have hΦ_prod : Φ = Prod.map eR Φ₂ := by
    funext ⟨s, ω₂⟩
    rfl
  have hm_Φ : Measurable Φ := by
    rw [hΦ_prod]
    exact (hm_eR.comp measurable_fst).prodMk (hm_Φ₂.comp measurable_snd)
  have hm_Ψ : Measurable Ψ := (hm_eR_symm.comp measurable_fst).prodMk (hm_Ψ₂.comp measurable_snd)
  have hleft : Function.LeftInverse Ψ Φ := by
    rintro ⟨s, ω₂⟩
    refine Prod.ext (eR.symm_apply_apply s) (funext fun D => ?_)
    exact (congrArg (fun x => retractCellLabel Wᶜ (embedCellLabel Wᶜ (ω₂ x)))
      ((extFamilyEquiv A htag B_ext hfam).symm_apply_apply D)).trans
      (retractCellLabel_embedCellLabel Wᶜ (ω₂ D))
  have hrange_Φ₂ : Set.range Φ₂ =
      Set.univ.pi (fun _ : M.CellsE => Set.range (embedCellLabel Wᶜ)) := by
    ext ω'
    simp only [Set.mem_range, Φ₂, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨ω₂, rfl⟩ c
      exact ⟨ω₂ (eC.symm c), rfl⟩
    · intro hc
      choose p hp using hc
      refine ⟨fun D => p (eC D), funext fun c => ?_⟩
      simpa only [eC.apply_symm_apply] using hp c
  have hrange_eq : Set.range Φ = {σ' : M.LocLabel | ∀ c : M.CellsE, (σ'.2 c).2 ⊆ Wᶜ} := by
    ext ⟨s', ω'⟩
    change (∃ ω : JointState.ReadSpace W τ (selection B_ext.family T) ↥B_ext.family,
        (eR ω.1, Φ₂ ω.2) = (s', ω')) ↔ ∀ c : M.CellsE, (ω' c).2 ⊆ Wᶜ
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s, ω₂⟩, _, rfl⟩ c
      have hmem : embedCellLabel Wᶜ (ω₂ (eC.symm c)) ∈ Set.range (embedCellLabel Wᶜ) :=
        ⟨_, rfl⟩
      rw [range_embedCellLabel Wᶜ] at hmem
      exact hmem.2
    · intro hc
      have hω' : ω' ∈ Set.range Φ₂ := by
        rw [hrange_Φ₂]
        intro c _
        rw [range_embedCellLabel Wᶜ]
        exact ⟨trivial, hc c⟩
      obtain ⟨ω₂, rfl⟩ := hω'
      exact ⟨(eR.symm s', ω₂), eR.apply_symm_apply s', rfl⟩
  have hrange_prod : Set.range Φ = Set.univ ×ˢ Set.range Φ₂ := by
    rw [hrange_eq, hrange_Φ₂]
    ext ⟨s', ω'⟩
    simp [range_embedCellLabel Wᶜ]
  have hm_range_cell : MeasurableSet (Set.range (embedCellLabel Wᶜ)) := by
    rw [range_embedCellLabel Wᶜ]
    exact MeasurableSet.univ.prod (Set.Countable.measurableSet (Set.to_countable _))
  have hm_range_Φ₂ : MeasurableSet (Set.range Φ₂) := by
    rw [hrange_Φ₂]
    exact MeasurableSet.univ_pi fun _ => hm_range_cell
  have hm_range_Φ : MeasurableSet (Set.range Φ) := by
    rw [hrange_prod]
    exact MeasurableSet.univ.prod hm_range_Φ₂
  have hME : MeasurableEmbedding Φ :=
    measurableEmbedding_of_leftInverse hm_Φ hm_Ψ hleft hm_range_Φ
  -- Compute `(readMeasure ...).map Φ`.
  have hcnt_eR : (Measure.count : Measure (Reading.ReadOutcome d L τ (selection B_ext.family T))).map eR =
      (Measure.count : Measure (M.ReadE → ZMod M.N)) := by
    ext s hs
    rw [Measure.map_apply hm_eR hs, Measure.count_apply (hm_eR hs),
      Measure.count_apply hs, ← eR.injective.encard_image (eR ⁻¹' s),
      Set.image_preimage_eq s eR.surjective]
  have hfin_cell : SigmaFinite ((Spin.labelMeasure ↥Wᶜ).map (embedCellLabel Wᶜ)) := by
    rw [map_embedCellLabel_labelMeasure Wᶜ]
    infer_instance
  have hfin_part : IsFiniteMeasure (JointState.partialLabelMeasure W ↥B_ext.family) := by
    unfold JointState.partialLabelMeasure
    infer_instance
  let mapPiEmb : (M.CellsE → Spin.Label ↥Wᶜ) → (M.CellsE → Spin.Label (Sites d L)) :=
    fun x c => embedCellLabel Wᶜ (x c)
  have hm_mapPiEmb : Measurable mapPiEmb :=
    Measurable.of_eval fun c => hm_emb.comp (measurable_pi_apply c)
  have hΦ₂_comp : Φ₂ =
      mapPiEmb ∘ MeasurableEquiv.piCongrLeft (fun _ : M.CellsE => Spin.Label ↥Wᶜ) eC := by
    funext ω₂ c
    simp [Φ₂, mapPiEmb, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hmap_Φ₂ : (JointState.partialLabelMeasure W ↥B_ext.family).map Φ₂ =
      (Body.allMeasure (Sites d L) M.CellsE).restrict (Set.range Φ₂) := by
    change (Measure.pi (fun _ : ↥B_ext.family => Spin.labelMeasure ↥Wᶜ)).map Φ₂ =
      (Measure.pi (fun _ : M.CellsE => Spin.labelMeasure (Sites d L))).restrict (Set.range Φ₂)
    conv_lhs => rw [hΦ₂_comp]
    rw [← Measure.map_map hm_mapPiEmb (MeasurableEquiv.piCongrLeft _ eC).measurable,
      Measure.pi_map_piCongrLeft eC (μ := fun _ : M.CellsE => Spin.labelMeasure ↥Wᶜ)]
    dsimp only [mapPiEmb]
    rw [Measure.pi_map_pi (fun _ => hm_emb.aemeasurable)]
    simp_rw [map_embedCellLabel_labelMeasure Wᶜ]
    rw [hrange_Φ₂, Measure.restrict_pi_pi]
  have hmap_Φ : (JointState.readMeasure W τ (selection B_ext.family T) ↥B_ext.family).map Φ =
      M.locMeasure.restrict (Set.range Φ) := by
    unfold JointState.readMeasure SpinMeasurementSetup.locMeasure
    rw [hrange_prod, hΦ_prod, ← Measure.map_prod_map Measure.count _ hm_eR hm_Φ₂,
      hcnt_eR, hmap_Φ₂, ← Measure.prod_restrict, Measure.restrict_univ]
  exact ⟨hME, hrange_eq, hmap_Φ⟩

private lemma locWeight_eq_zero_outside_range
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ) (ψ : κ → Amp (Sites d L))
    {σ' : ((restrict A T).setup hτ ψ).LocLabel}
    (hnot : σ' ∉ Set.range (embedLocLabel T A htag B_ext hfam hτ ψ)) :
    ((restrict A T).setup hτ ψ).locWeight σ' = 0 := by
  let M := (restrict A T).setup hτ ψ
  have hrange := (measurableEmbedding_and_map_embedLocLabel T A htag B_ext hfam hτ ψ).2.1
  rw [hrange, Set.mem_ofPred] at hnot
  push Not at hnot
  obtain ⟨c₀, hc₀⟩ := hnot
  unfold SpinMeasurementSetup.locWeight holeWeight SpinMeasurementSetup.locAmp
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun X _ => ?_
  suffices h0 : locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 p.1) p.2 X = 0 by
    rw [h0]; simp
  unfold locHoleAmp
  split_ifs with hE0
  · refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · have hv0 : vecE M.cell M.cellsE X σ'.2 σ = 0 := by
        unfold vecE
        refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
        have hnsub : ¬((σ'.2 c₀).2 ⊆ Body.cellSites M.cell X c₀.1) := by
          intro hsub
          apply hc₀
          intro z hz
          have hz_cell : A.cell z = c₀.1 := (Finset.mem_filter.mp (hsub hz)).2.1
          have hzE : z ∈ A.extRegion :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_cell ▸ c₀.2⟩
          rwa [hE] at hzE
        unfold Spin.cellVec
        rw [ite_eq_right (fun h => hnsub h.1)]
        rfl
      rw [hv0, map_zero, zero_mul]
    · rfl
  · rfl

set_option maxHeartbeats 1800000 in
private lemma locHoleAmp_eq_gauge_mul_side_f
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (ω : JointState.ReadSpace W τ (selection B_ext.family T) ↥B_ext.family)
    (k : κ) (ζ : TJConf ↥W) (Y : Finset ↥Wᶜ) :
    let M := (restrict A T).setup hτ (JointState.coordAmp f)
    let σ' := embedLocLabel T A htag B_ext hfam hτ (JointState.coordAmp f) ω
    let s_side := thinSide B_ext T τ hf
    let X := joinHoleSet W ζ Y
    locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 k) (cfgInOf W ζ) X =
      (JointState.pairGauge (stdSign (Sites d L)) (JointState.regionGlueSign W) X : ℂ) *
        s_side.f ω k ζ Y := by
  dsimp only
  let M := (restrict A T).setup hτ (JointState.coordAmp f)
  let σ' := embedLocLabel T A htag B_ext hfam hτ (JointState.coordAmp f) ω
  let s_side := thinSide B_ext T τ hf
  let X := joinHoleSet W ζ Y
  have hME : M.E = Wᶜ := hE
  have hpost : ∀ η : TJConf (Sites d L),
      M.postReadE σ'.1 k η = Reading.readWave d τ (selection B_ext.family T) ω.1 f η k := by
    intro η
    have hp := (restrict A T).postReadE_eq hτ (JointState.coordAmp f) σ'.1 k
    have h1 := congrFun hp η
    dsimp only [σ', embedLocLabel] at h1
    erw [Equiv.apply_symm_apply] at h1
    have h2 : Reading.readWave d τ ((restrict A T).P.filter fun D => A.tag D ∈ A.extCells)
          (castReadOutcome (family_restrict A B_ext T hfam) ω.1) (JointState.coordAmp f k).ofLp η =
        Reading.readWave d τ (selection B_ext.family T) ω.1 (JointState.coordAmp f k).ofLp η :=
      congrFun (readWave_castReadOutcome (family_restrict A B_ext T hfam) ω.1 (JointState.coordAmp f k).ofLp) η
    have h3 : (LocalReading.smoothOp τ (selection B_ext.family T) ω.1 (JointState.coordAmp f k)).ofLp η =
        Reading.readWave d τ (selection B_ext.family T) ω.1 (JointState.coordAmp f k).ofLp η :=
      congrFun (LocalReading.smoothOp_apply τ (selection B_ext.family T) ω.1 (JointState.coordAmp f k)) η
    have h4 : (JointState.coordAmp (Reading.readWave d τ (selection B_ext.family T) ω.1 f) k).ofLp η =
        (LocalReading.smoothOp τ (selection B_ext.family T) ω.1 (JointState.coordAmp f k)).ofLp η :=
      congrFun (congrArg WithLp.ofLp (JointState.coordAmp_readWave f ω.1 k)) η
    exact (h1.trans h2).trans (h3.symm.trans h4.symm)
  have hE0 : ∀ z ∈ M.E, cfgInOf W ζ z = 0 := fun z hz =>
    cfgInOf_dummy W ζ Y z (Finset.mem_union_left _ (hME ▸ hz))
  unfold locHoleAmp
  rw [ite_eq_left hE0]
  have hrw : (∑ σ : Spin.Cfg (Sites d L),
      if ∀ z, z ∉ M.E → σ z = cfgInOf W ζ z then
        conj (vecE M.cell M.cellsE X σ'.2 σ) * toHoleCfg X (M.postReadE σ'.1 k) σ
      else 0) =
    ∑ σ ∈ Finset.univ.filter (fun σ : Spin.Cfg (Sites d L) =>
        ∀ z, z ∉ Wᶜ → σ z = cfgInOf W ζ z),
      conj (vecE M.cell M.cellsE X σ'.2 σ) * toHoleCfg X (M.postReadE σ'.1 k) σ := by
    rw [hME, Finset.sum_filter]
  rw [hrw]
  change _ = (JointState.pairGauge (stdSign (Sites d L)) (JointState.regionGlueSign W) X : ℂ) *
    Body.ampl B_ext.index Y ω.2
      (holeVec (JointState.partialSliceWave W (Reading.readWave d τ (selection B_ext.family T) ω.1 f) k ζ) Y)
  unfold Body.ampl
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun σ : Spin.Cfg (Sites d L) => fun y : ↥Wᶜ => σ y.1)
    (spliceCfg Wᶜ (cfgInOf W ζ)) ?_ ?_ ?_ ?_ ?_
  · intro σ _; exact Finset.mem_univ _
  · intro σ_E _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun z hz => spliceCfg_outside Wᶜ (cfgInOf W ζ) σ_E hz⟩
  · intro σ hσ
    funext z
    by_cases hz : z ∈ Wᶜ
    · simp [spliceCfg, hz]
    · simp [spliceCfg, hz, ((Finset.mem_filter.mp hσ).2 z hz).symm]
  · intro σ_E _; exact spliceCfg_restrict Wᶜ (cfgInOf W ζ) σ_E
  · intro σ hσ
    let σ_E : Spin.Cfg ↥Wᶜ := fun y => σ y.1
    have hσ_out : ∀ z, z ∉ Wᶜ → σ z = cfgInOf W ζ z := (Finset.mem_filter.mp hσ).2
    let eC : ↥B_ext.family ≃ {c : ι // c ∈ A.extCells} := extFamilyEquiv A htag B_ext hfam
    have hvec : vecE M.cell M.cellsE X σ'.2 σ =
        ∏ D : ↥B_ext.family, Spin.cellVec (Body.cellSites B_ext.index Y D) (ω.2 D) σ_E := by
      unfold vecE
      change (∏ c : {c : ι // c ∈ A.extCells},
          Spin.cellVec (Body.cellSites A.cell X c.1) (σ'.2 c) σ) = _
      rw [← eC.prod_comp]
      refine Finset.prod_congr rfl fun D _ => ?_
      have hs_eq : (Body.cellSites B_ext.index Y D).map ⟨Subtype.val, Subtype.val_injective⟩ =
          Body.cellSites A.cell X (eC D).1 := by
        ext z
        simp only [Finset.mem_map, Body.cellSites, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨y, ⟨hyD, hyY⟩, rfl⟩
          refine ⟨?_, ?_⟩
          · rw [← extFamilyEquiv_index_val A htag B_ext hfam y, hyD]
          · intro hyX
            have h1 : JointState.regionEquiv W (Sum.inr y) ∈ X := hyX
            exact hyY ((Tensor.inr_mem_joinS (JointState.regionEquiv W)).mp h1)
        · rintro ⟨hzc, hzX⟩
          have hzE : z ∈ A.extRegion :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzc ▸ (eC D).2⟩
          have hzWc : z ∈ Wᶜ := hE ▸ hzE
          let y : ↥Wᶜ := ⟨z, hzWc⟩
          refine ⟨y, ⟨?_, ?_⟩, rfl⟩
          · apply eC.injective
            apply Subtype.ext
            exact (extFamilyEquiv_index_val A htag B_ext hfam y).trans hzc
          · intro hyY
            exact hzX ((Tensor.inr_mem_joinS (JointState.regionEquiv W)).mpr hyY)
      dsimp only [σ', embedLocLabel, embedCellLabel]
      change Spin.cellVec (Body.cellSites A.cell X (eC D).1)
          ((ω.2 (eC.symm (eC D))).1,
            ((ω.2 (eC.symm (eC D))).2).map ⟨Subtype.val, Subtype.val_injective⟩) σ = _
      rw [eC.symm_apply_apply D, ← hs_eq]
      exact cellVec_embed Wᶜ (Body.cellSites B_ext.index Y D) (ω.2 D) σ
    rw [hvec]
    have hdum_iff : (∀ z ∈ X, σ z = 0) ↔ (∀ y ∈ Y, σ_E y = 0) := by
      constructor
      · intro h y hy
        exact h y.1 ((Tensor.inr_mem_joinS (JointState.regionEquiv W)).mpr hy)
      · intro h z hzX
        by_cases hzWc : z ∈ Wᶜ
        · have hyY : (⟨z, hzWc⟩ : ↥Wᶜ) ∈ Y :=
            (Tensor.inr_mem_joinS (JointState.regionEquiv W)).mp hzX
          exact h ⟨z, hzWc⟩ hyY
        · rw [hσ_out z hzWc]
          exact cfgInOf_dummy W ζ Y z (Finset.mem_union_right _ hzX)
    unfold toHoleCfg
    rw [HubbardDoping.holeVec_eq]
    by_cases hy0 : ∀ y ∈ Y, σ_E y = 0
    · rw [ite_eq_left (hdum_iff.mpr hy0), ite_eq_left hy0, hpost (mkTJ X σ)]
      unfold JointState.partialSliceWave
      have hconf : mkTJ X σ = Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E) := by
        funext z
        by_cases hzW : z ∈ W
        · rw [JointState.joinT_regionEquiv_of_mem W ζ (mkConf Y σ_E) hzW]
          let u : ↥W := ⟨z, hzW⟩
          have huX : z ∈ X ↔ u ∈ holes ζ :=
            Tensor.inl_mem_joinS (JointState.regionEquiv W) (a := u)
          unfold mkTJ
          by_cases hu : u ∈ holes ζ
          · rw [ite_eq_left (huX.mpr hu)]
            exact ((Finset.mem_filter.mp hu).2).symm
          · rw [ite_eq_right (mt huX.mp hu)]
            have hnotWc : z ∉ Wᶜ := fun h => (Finset.mem_compl.mp h) hzW
            rw [hσ_out z hnotWc]
            have hne : ζ u ≠ none := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
            simp only [cfgInOf, dite_eq_left hzW]
            change some ((ζ u).getD 0) = ζ u
            rw [hb]; rfl
        · have hzWc : z ∈ Wᶜ := Finset.mem_compl.mpr hzW
          let y : ↥Wᶜ := ⟨z, hzWc⟩
          have hzr : Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E) z =
              mkConf Y σ_E y :=
            Tensor.joinT_inr (JointState.regionEquiv W) ζ (mkConf Y σ_E) y
          rw [hzr]
          have hyX : z ∈ X ↔ y ∈ Y :=
            Tensor.inr_mem_joinS (JointState.regionEquiv W) (b := y)
          unfold mkTJ mkConf
          by_cases hy : y ∈ Y
          · rw [ite_eq_left (hyX.mpr hy), ite_eq_left hy]
          · rw [ite_eq_right (mt hyX.mp hy), ite_eq_right hy]
      rw [hconf]
      have hholes : holes (Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E)) = X := by
        rw [Tensor.holes_joinT, holes_mkConf]; rfl
      unfold JointState.regionGauge
      rw [hholes]
      have hg_sq : (JointState.pairGauge (stdSign (Sites d L))
            (JointState.regionGlueSign W) X : ℂ) *
          (JointState.pairGauge (stdSign (Sites d L))
            (JointState.regionGlueSign W) X : ℂ) = 1 := by
        exact_mod_cast JointState.pairGauge_sq (stdSign (Sites d L))
          (JointState.regionGlueSign W) X
      set gX : ℂ := (JointState.pairGauge (stdSign (Sites d L))
        (JointState.regionGlueSign W) X : ℂ)
      linear_combination -(conj (∏ D : ↥B_ext.family,
        Spin.cellVec (Body.cellSites B_ext.index Y D) (ω.2 D) σ_E) *
        Reading.readWave d τ (selection B_ext.family T) ω.1 f
          (Tensor.joinT (JointState.regionEquiv W) ζ (mkConf Y σ_E)) k) * hg_sq
    · rw [ite_eq_right (mt hdum_iff.mp hy0), ite_eq_right hy0, mul_zero, mul_zero]

/-- Pointwise agreement of weights and normalized one-body `Pair`s between `JointState.Side`
(`thinSide B_ext T τ hf`) and `((restrict A T).setup hτ (JointState.coordAmp f))` on `embedLocLabel`. -/
theorem side_mass_and_pair_eq_embedLocLabel
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (ω : JointState.ReadSpace W τ (selection B_ext.family T) ↥B_ext.family) :
    let M := (restrict A T).setup hτ (JointState.coordAmp f)
    let σ' := embedLocLabel T A htag B_ext hfam hτ (JointState.coordAmp f) ω
    let s_side := thinSide B_ext T τ hf
    s_side.mass ω = M.locWeight σ' ∧ s_side.pair ω = M.locPair σ' := by
  dsimp only
  let M := (restrict A T).setup hτ (JointState.coordAmp f)
  let σ' := embedLocLabel T A htag B_ext hfam hτ (JointState.coordAmp f) ω
  let s_side := thinSide B_ext T τ hf
  let eC : ↥B_ext.family ≃ {c : ι // c ∈ A.extCells} := extFamilyEquiv A htag B_ext hfam
  -- 1. Spinor agreement on all sites `x : Sites d L`.
  have hχ : s_side.χ ω = M.locSpinor σ'.2 := by
    funext x
    unfold JointState.Side.χ JointState.labelSpinor SpinMeasurementSetup.locSpinor conjDirVec
    by_cases hx : x ∈ Wᶜ
    · have hxc : A.cell x ∈ A.extCells := by
        have hxE : x ∈ A.extRegion := hE.symm ▸ hx
        exact (Finset.mem_filter.mp hxE).2
      change star (if hx' : x ∈ Wᶜ then Spin.dirVec (ω.2 (B_ext.index ⟨x, hx'⟩)).1 else ![1, 0]) =
        if hxc' : A.cell x ∈ A.extCells then star (Spin.dirVec (σ'.2 ⟨A.cell x, hxc'⟩).1)
        else ![1, 0]
      rw [dite_eq_left hx, dite_eq_left hxc]
      have hid : eC.symm ⟨A.cell x, hxc⟩ = B_ext.index ⟨x, hx⟩ := by
        apply eC.injective
        rw [eC.apply_symm_apply]
        apply Subtype.ext
        exact (extFamilyEquiv_index_val A htag B_ext hfam ⟨x, hx⟩).symm
      dsimp only [σ', embedLocLabel, embedCellLabel]
      change star (Spin.dirVec (ω.2 (B_ext.index ⟨x, hx⟩)).1) =
        star (Spin.dirVec (ω.2 (eC.symm ⟨A.cell x, hxc⟩)).1)
      rw [hid]
    · have hxc : A.cell x ∉ A.extCells := by
        intro hc
        have hxE : x ∈ A.extRegion := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc⟩
        exact hx (hE ▸ hxE)
      change star (if hx' : x ∈ Wᶜ then Spin.dirVec (ω.2 (B_ext.index ⟨x, hx'⟩)).1 else ![1, 0]) =
        if hxc' : A.cell x ∈ A.extCells then star (Spin.dirVec (σ'.2 ⟨A.cell x, hxc'⟩).1)
        else ![1, 0]
      rw [dite_eq_right hx, dite_eq_right hxc]
      funext i
      fin_cases i <;> simp
  -- 2. Weight agreement `s_side.mass ω = M.locWeight σ'`.
  let postE : κ → Amp (Sites d L) := M.postReadE σ'.1
  let lAmp : κ × Spin.Cfg (Sites d L) → Finset (Sites d L) → ℂ := M.locAmp σ'
  have hmass_k : ∀ k : κ,
      (∑ ζ : TJConf ↥W, ∑ Y : Finset ↥Wᶜ, ‖s_side.f ω k ζ Y‖ ^ 2) =
      ∑ τ_I : Spin.Cfg (Sites d L), ∑ X : Finset (Sites d L),
        ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) τ_I X‖ ^ 2 := by
    intro k
    have hlhs_prod : (∑ ζ : TJConf ↥W, ∑ Y : Finset ↥Wᶜ, ‖s_side.f ω k ζ Y‖ ^ 2) =
        ∑ p : TJConf ↥W × Finset ↥Wᶜ, ‖s_side.f ω k p.1 p.2‖ ^ 2 :=
      (Fintype.sum_prod_type fun p : TJConf ↥W × Finset ↥Wᶜ => ‖s_side.f ω k p.1 p.2‖ ^ 2).symm
    have hrhs_prod : (∑ τ_I : Spin.Cfg (Sites d L), ∑ X : Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) τ_I X‖ ^ 2) =
        ∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2 :=
      (Fintype.sum_prod_type fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
        ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2).symm
    rw [hlhs_prod, hrhs_prod]
    have hrhs_filt :
        (∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2) =
        ∑ q ∈ Finset.univ.filter (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
            ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases h0 : ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]
        push Not at h0
        have hd := dummy_locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.2 q.1
          (by simpa only [show M.E = Wᶜ from hE] using h0)
        dsimp only at hd
        change ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 q.2‖ ^ 2 = 0
        rw [hd]; simp
    rw [hrhs_filt]
    refine Finset.sum_nbij' (fun p : TJConf ↥W × Finset ↥Wᶜ => (cfgInOf W p.1, joinHoleSet W p.1 p.2))
      (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) => (mkInTJ W q.1 q.2, projOut W q.2))
      ?_ ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cfgInOf_dummy W p.1 p.2⟩
    · intro q _; exact Finset.mem_univ _
    · rintro ⟨ζ, Y⟩ _
      exact Prod.ext (mkInTJ_cfgInOf W ζ Y) (projOut_joinHoleSet W ζ Y)
    · rintro ⟨τ_I, X⟩ hq
      exact Prod.ext (cfgInOf_mkInTJ W (Finset.mem_filter.mp hq).2)
        (joinHoleSet_mkInTJ W τ_I X)
    · rintro ⟨ζ, Y⟩ _
      dsimp only
      have hloc := locHoleAmp_eq_gauge_mul_side_f T A htag B_ext hE hfam hτ hf ω k ζ Y
      change _ = ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 k)
        (cfgInOf W ζ) (joinHoleSet W ζ Y)‖ ^ 2
      rw [hloc, HubbardDoping.norm_sign_mul (JointState.pairGauge_sq _ _ _)]
  have hmass : s_side.mass ω = M.locWeight σ' := by
    have hrhs_wt : M.locWeight σ' =
        ∑ p : κ × Spin.Cfg (Sites d L), ∑ X : Finset (Sites d L),
          ‖locHoleAmp M.cell M.E M.cellsE σ'.2 (postE p.1) p.2 X‖ ^ 2 := rfl
    rw [hrhs_wt]
    unfold JointState.Side.mass JointState.nsqSide
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hmass_k k]
    exact Finset.sum_congr rfl fun ζ _ => PiLp.norm_sq_eq_of_L2 _ _
  -- 3. Off-diagonal unnormalized density matrix agreement.
  have hunnorm : unnormHoleGamma (stdSign (Sites d L)) Wᶜ (s_side.χ ω) (s_side.embedded ω) =
      unnormHoleGamma (stdSign (Sites d L)) M.E (M.locSpinor σ'.2) (M.locAmp σ') := by
    ext ⟨x, a⟩ ⟨y, b⟩
    have hlhs_entry :
        unnormHoleGamma (stdSign (Sites d L)) Wᶜ (s_side.χ ω) (s_side.embedded ω) (x, a) (y, b) =
          (s_side.mass ω : ℂ) * (s_side.pair ω).Γ (x, a) (y, b) := by
      have h := congrFun (congrFun (holeWeight_smul_pauliPair_Γ (stdSign (Sites d L)) Wᶜ
        (s_side.χ ω) (s_side.χ_unit ω) (s_side.embedded ω)) (x, a)) (y, b)
      rw [JointState.Side.weight_embedded] at h
      exact h.symm
    rw [hlhs_entry]
    by_cases hxy : x ∈ Wᶜ ∧ y ∈ Wᶜ
    · let ix : ↥Wᶜ := ⟨x, hxy.1⟩
      let jy : ↥Wᶜ := ⟨y, hxy.2⟩
      rw [s_side.mass_pair ω ix jy a b]
      have hxyE : x ∈ M.E ∧ y ∈ M.E := by simpa only [show M.E = Wᶜ from hE] using hxy
      simp only [unnormHoleGamma, Matrix.of_apply, ite_eq_left hxyE]
      rw [← hχ]
      congr 1
      have hrhs_amp :
          (∑ p : M.κ × Spin.Cfg (Sites d L), ∑ Xhat : Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (M.locAmp σ' p) Xhat x *
              conj (Body.amp (stdSign (Sites d L)).sgn (M.locAmp σ' p) Xhat y)) =
          ∑ p : κ × Spin.Cfg (Sites d L), ∑ Xhat : Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp p) Xhat x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp p) Xhat y) := rfl
      rw [hrhs_amp, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hinner_rw : ∀ ζ : TJConf ↥W,
          ⟪annihilate jy (s_side.f ω k ζ),
            annihilate ix (s_side.f ω k ζ)⟫_ℂ =
          ∑ Yhat : Finset ↥Wᶜ,
            Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat ix *
              conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat jy) := by
        intro ζ
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun Yhat _ => ?_
        simp only [RCLike.inner_apply, JointState.annihilate_apply_eq_amp]
      simp_rw [hinner_rw]
      have hlhs_prod2 :
          (∑ ζ : TJConf ↥W, ∑ Yhat : Finset ↥Wᶜ,
            Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat ix *
              conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat jy)) =
          ∑ p : TJConf ↥W × Finset ↥Wᶜ,
            Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 ix *
              conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 jy) :=
        (Fintype.sum_prod_type fun p : TJConf ↥W × Finset ↥Wᶜ =>
          Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 ix *
            conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k p.1) p.2 jy)).symm
      have hrhs_prod2 :
          (∑ τ_I : Spin.Cfg (Sites d L), ∑ Xhat : Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, τ_I)) Xhat x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, τ_I)) Xhat y)) =
          ∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y) :=
        (Fintype.sum_prod_type fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
          Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
            conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y)).symm
      rw [hlhs_prod2, hrhs_prod2]
      have hrhs_filt :
          (∑ q : Spin.Cfg (Sites d L) × Finset (Sites d L),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y)) =
          ∑ q ∈ Finset.univ.filter (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) =>
              ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0),
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 x *
              conj (Body.amp (stdSign (Sites d L)).sgn (lAmp (k, q.1)) q.2 y) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h0 : ∀ z ∈ Wᶜ ∪ q.2, q.1 z = 0
        · rw [ite_eq_left h0]
        · rw [ite_eq_right h0]
          push Not at h0
          obtain ⟨z, hz, hzne⟩ := h0
          unfold Body.amp
          by_cases hx_mem : x ∈ q.2
          · simp [hx_mem]
          · rw [ite_eq_right hx_mem]
            have hz_ins : z ∈ M.E ∪ insert x q.2 := by
              rw [show M.E = Wᶜ from hE]
              rcases Finset.mem_union.mp hz with h1 | h2
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem h2)
            have hd := dummy_locHoleAmp M.cell M.E M.cellsE σ'.2
              (postE k) (insert x q.2) q.1 ⟨z, hz_ins, hzne⟩
            dsimp only at hd
            change (((∏ w ∈ q.2, (stdSign (Sites d L)).sgn w x) •
              locHoleAmp M.cell M.E M.cellsE σ'.2 (postE k) q.1 (insert x q.2)) * _) = 0
            rw [hd, smul_zero, zero_mul]
      rw [hrhs_filt]
      refine Finset.sum_nbij'
        (fun p : TJConf ↥W × Finset ↥Wᶜ => (cfgInOf W p.1, joinHoleSet W p.1 p.2))
        (fun q : Spin.Cfg (Sites d L) × Finset (Sites d L) => (mkInTJ W q.1 q.2, projOut W q.2))
        ?_ ?_ ?_ ?_ ?_
      · intro p _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cfgInOf_dummy W p.1 p.2⟩
      · intro q _; exact Finset.mem_univ _
      · rintro ⟨ζ, Yhat⟩ _
        exact Prod.ext (mkInTJ_cfgInOf W ζ Yhat) (projOut_joinHoleSet W ζ Yhat)
      · rintro ⟨τ_I, Xhat⟩ hq
        exact Prod.ext (cfgInOf_mkInTJ W (Finset.mem_filter.mp hq).2)
          (joinHoleSet_mkInTJ W τ_I Xhat)
      · rintro ⟨ζ, Yhat⟩ _
        dsimp only
        let Xhat := joinHoleSet W ζ Yhat
        let c_Xhat : ℝ :=
          JointState.pairGauge (stdSign (Sites d L)) (JointState.regionGlueSign W) Xhat *
            ∏ u ∈ holes ζ, (-1 : ℝ)
        have hc_sq : c_Xhat * c_Xhat = 1 := by
          dsimp [c_Xhat]
          have hp1 := JointState.pairGauge_sq (stdSign (Sites d L))
            (JointState.regionGlueSign W) Xhat
          have hp2 : (∏ u ∈ holes ζ, (-1 : ℝ)) * (∏ u ∈ holes ζ, (-1 : ℝ)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun _ _ => by ring
          linear_combination ((∏ u ∈ holes ζ, (-1 : ℝ)) * (∏ u ∈ holes ζ, (-1 : ℝ))) * hp1 + hp2
        have hamp_pt : ∀ p : ↥Wᶜ,
            Body.amp (stdSign (Sites d L)).sgn (lAmp (k, cfgInOf W ζ)) Xhat p.1 =
              (c_Xhat : ℂ) * Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat p := by
          intro p
          have hp_mem : p.1 ∈ Xhat ↔ p ∈ Yhat :=
            Tensor.inr_mem_joinS (JointState.regionEquiv W) (b := p)
          unfold Body.amp
          by_cases hpY : p ∈ Yhat
          · rw [ite_eq_left (hp_mem.mpr hpY), ite_eq_left hpY, mul_zero]
          · have hpX : p.1 ∉ Xhat := mt hp_mem.mp hpY
            rw [ite_eq_right hpX, ite_eq_right hpY]
            have hins : insert p.1 Xhat = joinHoleSet W ζ (insert p Yhat) :=
              Tensor.insert_right (JointState.regionEquiv W) (holes ζ) Yhat p
            change ((∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 : ℝ) : ℂ) *
                locHoleAmp M.cell M.E M.cellsE σ'.2 (M.postReadE σ'.1 k)
                  (cfgInOf W ζ) (insert p.1 Xhat) =
              (c_Xhat : ℂ) *
                (((∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p : ℝ) : ℂ) *
                  s_side.f ω k ζ (insert p Yhat))
            rw [hins, locHoleAmp_eq_gauge_mul_side_f T A htag B_ext hE hfam hτ hf ω k ζ (insert p Yhat),
              ← hins, JointState.pairGauge_insert _ _ hpX]
            have hsign_cancel :
                (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                  (JointState.pairGauge (stdSign (Sites d L))
                    (JointState.regionGlueSign W) Xhat *
                    ∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                      (JointState.regionGlueSign W).sgn z p.1) =
                c_Xhat * ∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p := by
              have hprod1 : (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                  (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                    (JointState.regionGlueSign W).sgn z p.1) =
                  ∏ z ∈ Xhat, (JointState.regionGlueSign W).sgn z p.1 := by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_congr rfl fun z _ => ?_
                linear_combination ((JointState.regionGlueSign W).sgn z p.1) *
                  (stdSign (Sites d L)).sq_one z p.1
              have hprod2 : (∏ z ∈ Xhat, (JointState.regionGlueSign W).sgn z p.1) =
                  (∏ u ∈ holes ζ, (-1 : ℝ)) * ∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p := by
                dsimp [Xhat, joinHoleSet, JointState.regionGlueSign]
                have hp_eq : p.1 = JointState.regionEquiv W (Sum.inr p) := rfl
                conv_lhs => enter [2, z]; rw [hp_eq]
                rw [Tensor.prod_joinS (JointState.regionEquiv W) (holes ζ) Yhat]
                exact congrArg₂ (· * ·)
                  (Finset.prod_congr rfl fun a _ =>
                    Tensor.glue_lr (JointState.regionEquiv W) (stdSign ↥W) (stdSign ↥Wᶜ) a p)
                  (Finset.prod_congr rfl fun b _ =>
                    Tensor.glue_rr (JointState.regionEquiv W) (stdSign ↥W) (stdSign ↥Wᶜ) b p)
              dsimp [c_Xhat]
              calc (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                    (JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat *
                      ∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                        (JointState.regionGlueSign W).sgn z p.1)
                  = JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat *
                    ((∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1) *
                      (∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                        (JointState.regionGlueSign W).sgn z p.1)) := by ring
                _ = JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat *
                    (∏ z ∈ Xhat, (JointState.regionGlueSign W).sgn z p.1) := by rw [hprod1]
                _ = (JointState.pairGauge (stdSign (Sites d L))
                      (JointState.regionGlueSign W) Xhat * ∏ u ∈ holes ζ, (-1 : ℝ)) *
                    ∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p := by rw [hprod2]; ring
            have hsignC :
                ((∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 : ℝ) : ℂ) *
                  ((JointState.pairGauge (stdSign (Sites d L))
                    (JointState.regionGlueSign W) Xhat *
                    ∏ z ∈ Xhat, (stdSign (Sites d L)).sgn z p.1 *
                      (JointState.regionGlueSign W).sgn z p.1 : ℝ) : ℂ) =
                (c_Xhat : ℂ) * ((∏ w ∈ Yhat, (stdSign ↥Wᶜ).sgn w p : ℝ) : ℂ) := by
              exact_mod_cast hsign_cancel
            rw [← mul_assoc, hsignC, mul_assoc]
        rw [hamp_pt ix, hamp_pt jy, map_mul, Complex.conj_ofReal]
        have hc_sqC : (c_Xhat : ℂ) * (c_Xhat : ℂ) = 1 := by exact_mod_cast hc_sq
        linear_combination (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat ix *
          conj (Body.amp (stdSign ↥Wᶜ).sgn (s_side.f ω k ζ) Yhat jy)) * (-hc_sqC)
    · rw [JointState.Side.mass_off s_side ω (x, a) (y, b) hxy]
      have hxyE : ¬(x ∈ M.E ∧ y ∈ M.E) := by simpa only [show M.E = Wᶜ from hE] using hxy
      simp only [unnormHoleGamma, Matrix.of_apply, ite_eq_right hxyE]
  have hpair : s_side.pair ω = M.locPair σ' := by
    unfold JointState.Side.pair SpinMeasurementSetup.locPair
    exact pauliPair_eq_of_unnorm_eq (stdSign (Sites d L)) hE.symm hχ
      (s_side.χ_unit ω) (M.locSpinor_unit σ'.2)
      ((s_side.weight_embedded ω).trans hmass) hunnorm
  exact ⟨hmass, hpair⟩

/-- **Exact expectation equivalence between `JointState.Side` and `ReadCells.setup`**:
for every observable `G : Pair d L → ℝ`, the weighted expectation of `G (s_side.pair ω)` over
`JointState.readMeasure` equals the weighted expectation of `G (M.locPair σ')` over `M.locMeasure`. -/
theorem integral_side_eq_locMeasure
    (A : SpinMeasurementSetup.ReadCells d L ι)
    (htag : Function.Bijective (fun D : ↥A.P => A.tag D.1))
    (B_ext : JointState.ExteriorBoxes l W)
    (hE : A.extRegion = Wᶜ)
    (hfam : B_ext.family = A.P.filter fun D => A.tag D ∈ A.extCells)
    (hτ : 0 < τ)
    {f : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hf : nsq f = 1)
    (G : Pair d L → ℝ) :
    let M := (restrict A T).setup hτ (JointState.coordAmp f)
    let s_side := thinSide B_ext T τ hf
    let ν := JointState.readMeasure W τ (selection B_ext.family T) ↥B_ext.family
    (∫ ω, s_side.mass ω * G (s_side.pair ω) ∂ν) =
      ∫ σ', M.locWeight σ' * G (M.locPair σ') ∂M.locMeasure := by
  dsimp only
  let M := (restrict A T).setup hτ (JointState.coordAmp f)
  let Φ := embedLocLabel T A htag B_ext hfam hτ (JointState.coordAmp f)
  obtain ⟨hME, _, hmap⟩ :=
    measurableEmbedding_and_map_embedLocLabel T A htag B_ext hfam hτ (JointState.coordAmp f)
  have hpt : (fun ω => (thinSide B_ext T τ hf).mass ω * G ((thinSide B_ext T τ hf).pair ω)) =
      (fun ω => M.locWeight (Φ ω) * G (M.locPair (Φ ω))) := by
    funext ω
    obtain ⟨hm, hp⟩ := side_mass_and_pair_eq_embedLocLabel T A htag B_ext hE hfam hτ hf ω
    exact congrArg₂ (· * ·) hm (congrArg G hp)
  rw [hpt, ← hME.integral_map (fun σ' => M.locWeight σ' * G (M.locPair σ')), hmap]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun σ' hnot => by
    rw [locWeight_eq_zero_outside_range T A htag B_ext hE hfam hτ (JointState.coordAmp f) hnot,
      zero_mul]

end WeakExchange.ReadingMatch.Restricted
