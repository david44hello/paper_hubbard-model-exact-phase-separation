-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.AngleHot
public import WeakExchange.ReadingMatchSurface
public import ExactHubbard.ThinSurface
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU.Selected

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange


open MeasureTheory HubbardCoexistence.Phys HubbardCoexistence.Phys.Measurement
open HubbardSurface HubbardDoping HubbardDoping.Body HubbardDoping.Spin WeakExchange.ReadingMatch
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

open WeakExchange.ReadingMatch.Restricted
local instance instDecidableEqSitesComplex {d : Dim} {L : ℕ} : DecidableEq (Sites d L) :=
  inferInstanceAs (DecidableEq (Fin d.toNat → ZMod L))
variable {d : Dim} {L : ℕ} [NeZero L] {κ : Type} [Fintype κ]


abbrev Choice (d : Dim) (L m l : ℕ) := Geometry.PartSample d.toNat L m l → Finset (Region d L)

def recordBeta {m l : ℕ} (T : Choice d L m l) (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : TJConf (Sites d L) → EuclideanSpace ℂ κ) (a : Sites d L) : ℝ :=
  (∑ ϖ : Geometry.PartSample d.toNat L m l,
    ∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
      ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
        K.rawBadCharge (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
          (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) (enlarged d L q a)
      ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) /
    (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)

/-- Smooth+jittered complete-partition empty-volume observable (uniform average over
`ϖ : Geometry.PartSample d.toNat L m l` at threshold `2 * η`, matching `Exterior.empty`). -/
def recordEmpty {m l : ℕ} (T : Choice d L m l) (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : TJConf (Sites d L) → EuclideanSpace ℂ κ) (a : Sites d L) : ℝ :=
  (∑ ϖ : Geometry.PartSample d.toNat L m l,
    ∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
      ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
        K.rawEmptyVolume (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
          (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) (enlarged d L q a)
      ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) /
    (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)

lemma recordBeta_nonneg {m l : ℕ} (T : Choice d L m l) (hp : Geometry.ValidCellParams L m l)
    {τ : ℝ} (hτ : 0 < τ) (q : ℕ) {R w : ℝ} (K : Cells d L R w) (η : ℝ)
    (g : TJConf (Sites d L) → EuclideanSpace ℂ κ) (a : Sites d L) :
    0 ≤ recordBeta T hp hτ q K η g a := by
  unfold recordBeta
  refine div_nonneg (Finset.sum_nonneg fun ϖ _ => integral_nonneg fun σ => ?_)
    (Nat.cast_nonneg _)
  exact mul_nonneg (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight_nonneg σ)
    (K.rawBad_nonneg _ _ _ _)


set_option maxHeartbeats 3500000 in
/-- **Section 14.3 Surface-Shift Averaging (Equation 14.1) for `JointSnapped` on `Geometry.placement`**:
averaging `HotCubes.cubeB` and `HotCubes.cubeV` of the `JointSnapped` smooth+jittered exterior
measurement over `(τ, ϖ)` under `(Geometry.shiftLaw hshift).withUniform (Geometry.PartSample ...)`
bounds the expected collar charges on every corner `z_Q ∈ corners d L q` directly in terms of
`1 / s₁` times `recordBeta` and `recordEmpty` at threshold `2 * η`. -/
theorem placement_estimate
    {q m l : ℕ} (T : Choice d L m l) (hp : Geometry.ValidCellParams L m l) (D : Grid d L q)
    {R w M_shift A_surf τ η η' : ℝ} (K : Cells d L R w)
    (hw1 : 1 ≤ w) (hR1 : 1 ≤ R) (hL : 80 * w * R ≤ (L : ℝ)) (hq : 40 * w * R ≤ (q : ℝ))
    {S_O : Finset (Sites d L)} (hS_O : S_O ⊆ corners d L q)
    {weights : Fin d.toNat → Fin q → ℝ}
    (hshift : Geometry.IsBoundedShiftLaw d.toNat q M_shift weights)
    (hSurf : SurfaceLaw d R w A_surf q (S_O.biUnion (cube q))
      (Geometry.placement m l hshift (S_O.biUnion (cube q))))
    (hτ : 0 < τ)
    (hη'0 : 0 < η') (hη'1 : 2 * η' < rhoStarConst d)
    (hη0 : 0 < η) (h2η_le : 2 * η ≤ cellsEta0 d w η')
    {g : TJConf (Sites d L) → EuclideanSpace ℂ κ} (hu : nsq g = 1)
    {z_Q : Sites d L} (hz_Q : z_Q ∈ corners d L q) :
    let O := S_O.biUnion (cube q)
    let s₁ := (q : ℝ) / R
    let C_prob := (d.toNat : ℝ) * M_shift * (11 * w + 4 * (l : ℝ) / R)
    let μ_joint := (Geometry.shiftLaw hshift).withUniform (Geometry.PartSample d.toNat L m l)
    let hf_unit : nsq g = 1 := hu
    μ_joint.mean (fun e =>
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite e.1) e.2
      if hi : I.Nonempty then
        let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite e.1) e.2 hi
        let s_side := thinSide B_ext (T e.2) τ hf_unit
        let ν := JointState.readMeasure I τ (selection B_ext.family (T e.2)) ↥B_ext.family
        HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q
      else 0) ≤
      (C_prob * cellsTypesConst d w (2 * η) / s₁) * recordBeta T hp hτ q K η g z_Q ∧
    μ_joint.mean (fun e =>
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite e.1) e.2
      if hi : I.Nonempty then
        let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite e.1) e.2 hi
        let s_side := thinSide B_ext (T e.2) τ hf_unit
        let ν := JointState.readMeasure I τ (selection B_ext.family (T e.2)) ↥B_ext.family
        HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q
      else 0) ≤
      (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) * recordEmpty T hp hτ q K η g z_Q +
        (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
          recordBeta T hp hτ q K η g z_Q := by
  classical
  intro O s₁ C_prob μ_joint hf_unit
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hw_nn : 0 ≤ w := zero_le_one.trans hw1
  have hkq : K.k ≤ q := by
    have h1 : (K.k : ℝ) ≤ (q : ℝ) := K.size.2.trans (by linarith)
    exact_mod_cast h1
  have h2η_pos : 0 < 2 * η := by linarith
  have hCtypes_nn : 0 ≤ cellsTypesConst d w (2 * η) :=
    (cellsTypesConst_pos d hw_nn h2η_pos).le
  have hM_nn : 0 ≤ M_shift := by
    have hd_pos : 0 < d.toNat := by cases d <;> decide
    let i₀ : Fin d.toNat := ⟨0, hd_pos⟩
    let k₀ : Fin q := ⟨0, D.positive⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.positive
    have h0 : 0 ≤ M_shift / (q : ℝ) := (hshift.nonneg i₀ k₀).trans (hshift.le_bound i₀ k₀)
    have h1 := mul_nonneg h0 hq_pos.le
    rwa [div_mul_cancel₀ _ hq_pos.ne'] at h1
  have hCprob_nn : 0 ≤ C_prob / s₁ := by
    dsimp [C_prob, s₁]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr D.positive
    positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- ThickBoxes on every positive-weight draw `(τ, ϖ)`.
  have hThick_of_pos : ∀ (τ : Geometry.ShiftSample d.toNat q)
      (ϖ : Geometry.PartSample d.toNat L m l),
      0 < (Geometry.shiftLaw hshift).weight τ →
      ThickBoxes d q (Geometry.snappedSurface m l O (Geometry.shiftToSite τ) ϖ)ᶜ := by
    intro τ ϖ hτ_pos
    let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ) ϖ
    have he_pos : 0 < μ_joint.weight (τ, ϖ) := div_pos hτ_pos hcard_pos
    have hI_pos : 0 < (Geometry.placement m l hshift O).weight I := by
      unfold Geometry.placement Law.image
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (f := fun e : Geometry.ShiftSample d.toNat q × Geometry.PartSample d.toNat L m l =>
          if Geometry.snappedSurface m l O (Geometry.shiftToSite e.1) e.2 = I then
            μ_joint.weight e else 0)
        (fun e _ => by
          split_ifs
          · exact μ_joint.nonnegative e
          · exact le_rfl)
        (Finset.mem_univ (τ, ϖ)))
      rw [ite_eq_left rfl]
      exact he_pos
    exact (hSurf.1 I hI_pos).2.1
  let bCell (ϖ : Geometry.PartSample d.toNat L m l) (z_K : Sites d L) : ℝ :=
    ∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
      ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
        (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).badAt
            (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η) (K.large z_K) then
          1 + (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).localTrace (K.large z_K)
        else 0)
      ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure
  let eCell (ϖ : Geometry.PartSample d.toNat L m l) (z_K : Sites d L) : ℝ :=
    ∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
      ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
        (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).emptyAt
            (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η) (K.large z_K) then
          (1 : ℝ) else 0)
      ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure
  have hbCell_nn : ∀ ϖ z_K, 0 ≤ bCell ϖ z_K := fun ϖ z_K =>
    integral_nonneg fun σ => mul_nonneg
      (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight_nonneg σ)
      (by
        split_ifs
        · exact add_nonneg zero_le_one
            ((((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).localTrace_nonneg _)
        · exact le_rfl)
  have heCell_nn : ∀ ϖ z_K, 0 ≤ eCell ϖ z_K := fun ϖ z_K =>
    integral_nonneg fun σ => mul_nonneg
      (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight_nonneg σ)
      (by split_ifs <;> positivity)
  have hsum_bCell : ∀ ϖ : Geometry.PartSample d.toNat L m l,
      (∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K) =
        ∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
          ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
            K.rawBadCharge (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
              (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
          ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure := by
    intro ϖ
    unfold Cells.rawBadCharge bCell
    simp_rw [Finset.mul_sum]
    symm
    refine integral_finsetSum _ fun z_K _ => ?_
    have hm : Measurable (fun σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel =>
        ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
          (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).badAt
              (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η)
              (K.large z_K) then
            1 + (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).localTrace (K.large z_K)
          else 0)) :=
      ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).measurable_fullWeight.mul
        (Measurable.ite
          (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).measurablePairFamily_full.measurableSet_badAt
            R (2 * η) (K.large z_K))
          (measurable_const.add
            (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).measurablePairFamily_full.measurable_localTrace
              (K.large z_K)))
          measurable_const)
    refine (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).integral_fullWeight.1.const_mul
        (1 + ((K.large z_K).card : ℝ))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ => ?_)
    rw [norm_mul,
      Real.norm_of_nonneg (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight_nonneg σ),
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_
      (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight_nonneg σ)
    split_ifs
    · rw [Real.norm_of_nonneg (add_nonneg zero_le_one
        ((((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).localTrace_nonneg _))]
      linarith [(((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).localTrace_le_card
        (K.large z_K)]
    · rw [norm_zero]; exact add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hsum_eCell_le : ∀ ϖ : Geometry.PartSample d.toNat L m l,
      w ^ d.toNat * (∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K) ≤
        (8 : ℝ) ^ d.toNat *
          (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
            ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
              K.rawEmptyVolume (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
            ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) := by
    intro ϖ
    have hint_z : ∀ z_K : Sites d L,
        Integrable (fun σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel =>
          ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
            (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).emptyAt
                (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η)
                (K.large z_K) then (1 : ℝ) else 0))
          ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure := by
      intro z_K
      have hm : Measurable (fun σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel =>
          ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
            (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).emptyAt
                (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η)
                (K.large z_K) then (1 : ℝ) else 0)) :=
        ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).measurable_fullWeight.mul
          (Measurable.ite
            (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).measurablePairFamily_full.measurableSet_emptyAt
              R (2 * η) (K.large z_K))
            measurable_const measurable_const)
      refine ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).integral_fullWeight.1.mono'
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun σ => ?_)
      rw [norm_mul,
        Real.norm_of_nonneg (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight_nonneg σ)]
      split_ifs
      · rw [norm_one, mul_one]
      · rw [norm_zero, mul_zero]
        exact ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight_nonneg σ
    unfold Cells.rawEmptyVolume
    simp_rw [Finset.mul_sum]
    have hrhs_split :
        (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
          (∑ z_K ∈ K.inside (enlarged d L q z_Q),
            ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
              (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).emptyAt
                  (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η)
                  (K.large z_K) then vol d R (K.box z_K) else 0))
          ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) =
        ∑ z_K ∈ K.inside (enlarged d L q z_Q), vol d R (K.box z_K) * eCell ϖ z_K := by
      have hterm_eq : ∀ (z_K : Sites d L)
          (σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel),
          ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
            (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).emptyAt
                (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η)
                (K.large z_K) then vol d R (K.box z_K) else 0) =
          vol d R (K.box z_K) *
            (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
              (if (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ).emptyAt
                  (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) R (2 * η)
                  (K.large z_K) then (1 : ℝ) else 0)) := by
        intro z_K σ
        split_ifs <;> ring
      simp_rw [hterm_eq]
      rw [integral_finsetSum _ fun z_K _ => (hint_z z_K).const_mul _]
      exact Finset.sum_congr rfl fun z_K _ => integral_const_mul _ _
    rw [hrhs_split]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z_K _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (w_pow_le_eight_pow_mul_vol_box hR_pos hw_nn K z_K)
      (heCell_nn ϖ z_K)
  -- Helper averaging `∑ z_K ∈ cubeActiveCells ..., F ϖ z_K` over `(shiftLaw hshift)` for fixed `ϖ`.
  have hshift_sum_le : ∀ (ϖ : Geometry.PartSample d.toNat L m l) (F : Sites d L → ℝ),
      (∀ z_K, 0 ≤ F z_K) →
      (Geometry.shiftLaw hshift).mean (fun τ_s =>
        let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
        if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K else 0) ≤
      (C_prob / s₁) * ∑ z_K ∈ K.inside (enlarged d L q z_Q), F z_K := by
    intro ϖ F hF_nn
    have hpt_sub : ∀ τ_s : Geometry.ShiftSample d.toNat q,
        (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
         if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K else 0) ≤
        ∑ z_K ∈ K.inside (enlarged d L q z_Q),
          (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
           if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) *
            F z_K := by
      intro τ_s
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
      change (if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K else 0) ≤
        ∑ z_K ∈ K.inside (enlarged d L q z_Q),
          (if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) * F z_K
      by_cases hI : I.Nonempty
      · rw [ite_eq_left hI]
        have hsub := cubeActiveCells_subset_inside_enlarged D K hkq I hz_Q
        calc
          (∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, F z_K)
              = ∑ z_K ∈ K.inside (enlarged d L q z_Q) ∩ HotCubes.cubeActiveCells K q I z_Q,
                  F z_K := by
                rw [Finset.inter_eq_right.mpr hsub]
          _ = ∑ z_K ∈ K.inside (enlarged d L q z_Q),
                if z_K ∈ HotCubes.cubeActiveCells K q I z_Q then F z_K else 0 := by
                rw [Finset.sum_ite_mem]
          _ ≤ ∑ z_K ∈ K.inside (enlarged d L q z_Q),
                (if I.Nonempty ∧ z_K ∈ HotCubes.cubeActiveCells K q I z_Q then (1 : ℝ) else 0) *
                  F z_K := by
                refine Finset.sum_le_sum fun z_K _ => ?_
                by_cases hz : z_K ∈ HotCubes.cubeActiveCells K q I z_Q
                · rw [ite_eq_left hz, ite_eq_left ⟨hI, hz⟩, one_mul]
                · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.2), zero_mul]
      · rw [ite_eq_right hI]
        exact Finset.sum_nonneg fun z_K _ => mul_nonneg (by split_ifs <;> positivity) (hF_nn z_K)
    refine ((Geometry.shiftLaw hshift).mean_le fun τ_s _ => hpt_sub τ_s).trans ?_
    rw [Law.mean_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z_K _ => ?_
    simp_rw [mul_comm _ (F z_K)]
    rw [Law.mean_scale]
    exact mul_le_mul_of_nonneg_left
      (shiftLaw_prob_mem_cubeActiveCells_le hp D hR_pos hw_nn K hS_O hshift ϖ z_Q z_K)
      (hF_nn z_K)
  refine ⟨?_, ?_⟩
  · -- First bound: `cubeB`
    dsimp only [μ_joint]
    rw [Law.mean_withUniform]
    have hpt_B : ∀ (τ_s : Geometry.ShiftSample d.toNat q),
        0 < (Geometry.shiftLaw hshift).weight τ_s →
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
          if hi : I.Nonempty then
            let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite τ_s) ϖ hi
            let s_side := thinSide B_ext (T ϖ) τ hf_unit
            let ν := JointState.readMeasure I τ (selection B_ext.family (T ϖ)) ↥B_ext.family
            HotCubes.cubeB ν s_side.mass K η' q I s_side.pair z_Q
          else 0) / (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) ≤
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          cellsTypesConst d w (2 * η) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) := by
      intro τ_s hτ_pos
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ϖ _ => ?_) hcard_pos.le
      dsimp only
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
      by_cases hi : I.Nonempty
      · rw [dite_eq_left hi, ite_eq_left hi]
        have h12 := (Restricted.snapped_cubeB_cubeV_le_partReadCells (T ϖ) K hw1 hR1 hL hq hp O
          (Geometry.shiftToSite τ_s) ϖ hi (hThick_of_pos τ_s ϖ hτ_pos) hτ
          hη'0 hη'1 h2η_pos h2η_le hf_unit z_Q).1
        exact h12
      · rw [dite_eq_right hi, ite_eq_right hi, mul_zero]
    refine ((Geometry.shiftLaw hshift).mean_le hpt_B).trans ?_
    have hdiv_B : (fun τ_s : Geometry.ShiftSample d.toNat q =>
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          cellsTypesConst d w (2 * η) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)) =
        fun τ_s => (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            cellsTypesConst d w (2 * η) *
              (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
               if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [hdiv_B, Law.mean_scale, Law.mean_sum]
    have hper_ϖ : ∀ ϖ : Geometry.PartSample d.toNat L m l,
        (Geometry.shiftLaw hshift).mean (fun τ_s =>
          cellsTypesConst d w (2 * η) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K else 0)) ≤
        (C_prob * cellsTypesConst d w (2 * η) / s₁) *
          (∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K) := by
      intro ϖ
      rw [Law.mean_scale]
      have h1 := mul_le_mul_of_nonneg_left (hshift_sum_le ϖ (bCell ϖ) (hbCell_nn ϖ)) hCtypes_nn
      refine h1.trans_eq ?_
      ring
    calc
      ((Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            (Geometry.shiftLaw hshift).mean (fun τ_s =>
              cellsTypesConst d w (2 * η) *
                (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
                 if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, bCell ϖ z_K
                 else 0)))
          ≤ (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
              ∑ ϖ : Geometry.PartSample d.toNat L m l,
                (C_prob * cellsTypesConst d w (2 * η) / s₁) *
                  (∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϖ _ => hper_ϖ ϖ)
              (inv_nonneg.mpr hcard_pos.le)
      _ = (C_prob * cellsTypesConst d w (2 * η) / s₁) * recordBeta T hp hτ q K η g z_Q := by
            simp_rw [hsum_bCell]
            rw [← Finset.mul_sum]
            unfold recordBeta
            ring
  · -- Second bound: `cubeV`
    dsimp only [μ_joint]
    rw [Law.mean_withUniform]
    let vCell (ϖ : Geometry.PartSample d.toNat L m l) (z_K : Sites d L) : ℝ :=
      2 * eCell ϖ z_K + cellsTypesConst d w (2 * η) * bCell ϖ z_K
    have hvCell_nn : ∀ ϖ z_K, 0 ≤ vCell ϖ z_K := fun ϖ z_K =>
      add_nonneg (mul_nonneg zero_le_two (heCell_nn ϖ z_K))
        (mul_nonneg hCtypes_nn (hbCell_nn ϖ z_K))
    have hpt_V : ∀ (τ_s : Geometry.ShiftSample d.toNat q),
        0 < (Geometry.shiftLaw hshift).weight τ_s →
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
          if hi : I.Nonempty then
            let B_ext := JointState.ExteriorBoxes.snapped hp O (Geometry.shiftToSite τ_s) ϖ hi
            let s_side := thinSide B_ext (T ϖ) τ hf_unit
            let ν := JointState.readMeasure I τ (selection B_ext.family (T ϖ)) ↥B_ext.family
            HotCubes.cubeV ν s_side.mass K η' q I s_side.pair z_Q
          else 0) / (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) ≤
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          w ^ (d.toNat - 1) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ) := by
      intro τ_s hτ_pos
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ϖ _ => ?_) hcard_pos.le
      dsimp only
      let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
      by_cases hi : I.Nonempty
      · rw [dite_eq_left hi, ite_eq_left hi]
        have h12 := (Restricted.snapped_cubeB_cubeV_le_partReadCells (T ϖ) K hw1 hR1 hL hq hp O
          (Geometry.shiftToSite τ_s) ϖ hi (hThick_of_pos τ_s ϖ hτ_pos) hτ
          hη'0 hη'1 h2η_pos h2η_le hf_unit z_Q).2
        refine h12.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hw_nn _))
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (cubeEmptyShellCells_subset_cubeActiveCells hw1 K q I z_Q)
          (fun z_K _ _ => hvCell_nn ϖ z_K)
      · rw [dite_eq_right hi, ite_eq_right hi, mul_zero]
    refine ((Geometry.shiftLaw hshift).mean_le hpt_V).trans ?_
    have hdiv_V : (fun τ_s : Geometry.ShiftSample d.toNat q =>
        (∑ ϖ : Geometry.PartSample d.toNat L m l,
          w ^ (d.toNat - 1) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0)) /
          (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)) =
        fun τ_s => (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            w ^ (d.toNat - 1) *
              (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
               if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0) :=
      funext fun _ => div_eq_inv_mul _ _
    rw [hdiv_V, Law.mean_scale, Law.mean_sum]
    have hwd : w ^ (d.toNat - 1) * w = w ^ d.toNat := by
      have hd1 : 1 ≤ d.toNat := by cases d <;> decide
      conv_rhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
    have hw_pos := zero_lt_one.trans_le hw1
    have hper_ϖ : ∀ ϖ : Geometry.PartSample d.toNat L m l,
        (Geometry.shiftLaw hshift).mean (fun τ_s =>
          w ^ (d.toNat - 1) *
            (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
             if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K else 0)) ≤
        (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) *
            (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
              ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
                K.rawEmptyVolume (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                  (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
              ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) +
          (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
            (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
              ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
                K.rawBadCharge (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                  (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
              ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) := by
      intro ϖ
      rw [Law.mean_scale]
      have h1 := mul_le_mul_of_nonneg_left (hshift_sum_le ϖ (vCell ϖ) (hvCell_nn ϖ))
        (pow_nonneg hw_nn (d.toNat - 1))
      refine h1.trans ?_
      dsimp only [vCell]
      rw [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      have he_part :
          w ^ (d.toNat - 1) * ((C_prob / s₁) * (2 * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K)) ≤
          (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) *
            (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
              ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
                K.rawEmptyVolume (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                  (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1) (enlarged d L q z_Q)
              ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) := by
        calc
          w ^ (d.toNat - 1) * ((C_prob / s₁) * (2 * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K))
              = (2 * (C_prob / s₁)) *
                  (w ^ (d.toNat - 1) * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K) := by
                ring
          _ = (2 * (C_prob / s₁) / w) *
                (w ^ d.toNat * ∑ z_K ∈ K.inside (enlarged d L q z_Q), eCell ϖ z_K) := by
              rw [← hwd]
              field_simp
          _ ≤ (2 * (C_prob / s₁) / w) *
                ((8 : ℝ) ^ d.toNat *
                  (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
                    ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
                      K.rawEmptyVolume (2 * η)
                        (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                        (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1)
                        (enlarged d L q z_Q)
                    ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure)) :=
              mul_le_mul_of_nonneg_left (hsum_eCell_le ϖ) (div_nonneg (mul_nonneg zero_le_two hCprob_nn) hw_nn)
          _ = _ := by ring
      have hb_part :
          w ^ (d.toNat - 1) *
              ((C_prob / s₁) *
                (cellsTypesConst d w (2 * η) *
                  ∑ z_K ∈ K.inside (enlarged d L q z_Q), bCell ϖ z_K)) =
            (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
              (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
                ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
                  K.rawBadCharge (2 * η) (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                    (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1)
                    (enlarged d L q z_Q)
                ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) := by
        rw [hsum_bCell ϖ]
        ring
      rw [mul_add, mul_add, hb_part]
      exact add_le_add he_part le_rfl
    calc
      ((Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
          ∑ ϖ : Geometry.PartSample d.toNat L m l,
            (Geometry.shiftLaw hshift).mean (fun τ_s =>
              w ^ (d.toNat - 1) *
                (let I := Geometry.snappedSurface m l O (Geometry.shiftToSite τ_s) ϖ
                 if I.Nonempty then ∑ z_K ∈ HotCubes.cubeActiveCells K q I z_Q, vCell ϖ z_K
                 else 0)))
          ≤ (Fintype.card (Geometry.PartSample d.toNat L m l) : ℝ)⁻¹ *
              ∑ ϖ : Geometry.PartSample d.toNat L m l,
                ((2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) *
                    (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
                      ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
                        K.rawEmptyVolume (2 * η)
                          (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                          (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1)
                          (enlarged d L q z_Q)
                      ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure) +
                  (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
                    (∫ σ : ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).FullLabel,
                      ((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullWeight σ *
                        K.rawBadCharge (2 * η)
                          (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullPair σ)
                          (((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullOmega σ.1)
                          (enlarged d L q z_Q)
                      ∂((restrict (partReadCells hp ϖ) (T ϖ)).setup hτ (JointState.coordAmp g)).fullMeasure)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ϖ _ => hper_ϖ ϖ)
              (inv_nonneg.mpr hcard_pos.le)
      _ = (2 * (8 : ℝ) ^ d.toNat * (C_prob / w) / s₁) * recordEmpty T hp hτ q K η g z_Q +
            (w ^ (d.toNat - 1) * C_prob * cellsTypesConst d w (2 * η) / s₁) *
              recordBeta T hp hτ q K η g z_Q := by
            rw [Finset.sum_add_distrib]
            simp_rw [← Finset.mul_sum]
            unfold recordEmpty recordBeta
            ring

end FixedU.Selected
