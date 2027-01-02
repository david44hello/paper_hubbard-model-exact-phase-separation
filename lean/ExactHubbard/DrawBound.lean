-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DrawPrices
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

open MeasureTheory Whitney HotCubes CrudeApply.Strip
open HubbardTexture (sq2)
open WeakExchange.Geometry Join Restore
variable {d : Dim} {L l : ℕ} [NeZero L] {U C₀ ε p a₀ D : ℝ}
  {Z : Interaction d} {g : TJConf (V d L) → ℝ} {f f' : Ensemble d L}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B W : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

open FullCharge GlueAverage CellSurface GluePrice
variable {q b : ℕ} {μ : ℝ} {O : Region d L}

def firstCharge (s : Side I τ P ι κ) (K : Cells d L R w)
    (O : Region d L) (C₀ ε ς ζ η : ℝ) (q kc : ℕ) :=
  let Q := qCube s R ζ ς kc q
  let Y := badCharge s K η q
  let H := HotCubes.hotCubes d q R O Q Y
  let cold := coldCubes d q R O Q Y
  (JointHotCut.areaCost d (kappaConst d+1) + hotArea d C₀ ε) * ((q:ℝ)/R)^(d.toNat-1) * H.card +
    R^2 * (2 * nearConst d * ∑ z ∈ cold, Q z) + priceAfterCut s K O H ς ζ η q

def drawCharge (hp : CellParams L b l) (K K' : Cells d L R w) (O : Region d L)
    (C₀ ε ς ζ η τ : ℝ) {ψ : TJConf (V d L) → EuclideanSpace ℂ κ}
    {φ : TJConf (V d L) → EuclideanSpace ℂ κ'} (hψ : nsq ψ = 1) (hφ : nsq φ = 1) (z : GlueAverage.Draw d L q b l)
    (hi : (left O z).Nonempty) (hb : (right (gap R w) O z).Nonempty) :=
  let hv := validCellParams_iff_cellParams.mpr hp
  let v : Sites d L := shiftToSite z.1.1
  let A := ExteriorBoxes.snapped hv O v z.1.2 hi
  let A' := ExteriorBoxes.snapped hv (outerSet (gap R w) O) v z.2 hb
  let s := A.side τ hψ
  let r := A'.side τ hφ
  let kc := Crude.dyadicCutoff ς ζ R
  firstCharge s K O C₀ ε ς ζ η q kc + sideBudget r K' O ς ζ η 24 q kc


lemma price_add {X Y M P F G D B : ℝ}
    (h : X ≤ Y + (M + F + G + D + B)) (hp : F + G ≤ P) :
    X ≤ Y + (M + P + D + B) := by
  linarith only [h,hp]

set_option maxHeartbeats 2400000 in
theorem draw_bound (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q b l : ℕ} [NeZero L] {R U m C₀ ε p a₀ η τ b₁ : ℝ},
      R₀ ≤ R → η ≤ η₀ →
    ∀ {Z : Interaction d}, AllowedAt Z L U C₀ b₁ ε m → Lowest Z U a₀ m L p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g),
      |a₀ - exchangeDensity d.toNat| ≤ ε → R = polaronR d U →
    ∀ k : V d L → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope d U m C₀
    |μ-kappaConst d| ≤ δ →
    ∀ (_D : DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R))
      (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L b l)
      (S : Region d L), S ⊆ corners d L q →
    let O := S.biUnion (cube q)
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] {f f' : Ensemble d L}
      {ψ : TJConf (V d L) → EuclideanSpace ℂ κ} {φ : TJConf (V d L) → EuclideanSpace ℂ κ'}
      (hψ : nsq ψ = 1) (hφ : nsq φ = 1),
    Records g f ψ → Records g f' φ → 0 < τ → SectorMixture ψ → SectorMixture φ →
    ∀ (z : GlueAverage.Draw d L q b l), 0 < (draws d L hq b l).weight z →
    let I := left O z
    let B := right (gap R w) O z
    ∀ hi : I.Nonempty, ∀ hb : B.Nonempty,
    margin (d := d) U p C₀ ε k I B ≤
      f.energy Z U a₀ m I k + chargeEdge U f I +
      (f'.energy Z U a₀ m B 0 + chargeEdge U f' B) +
      (drawCharge hp K K' O C₀ ε ς ζ η τ hψ hφ z hi hb +
        bulkError R μ I B + bondFee d R I B) := by
  obtain ⟨a,ha,hhot⟩ := physical_snapped d (kappaConst d+1)
  obtain ⟨e,δ,b₀,he,hδ,hb₀,hselect⟩ := select_direction d hw hς hs hζ hζw
  refine ⟨e,δ,max a b₀,he,hδ,hb₀.trans (le_max_right _ _),?_⟩
  intro L q b l _ R U m C₀ ε p a₀ η τ b₁ hR hη Z hA hmin ht hU g hg haZ hr k hk μ
    hμ D K K' hq hp S hS O κ κ' _ _ f f' ψ φ hψ hφ hf hf' hτ h₁ h₂ z hz I B hi hB
  obtain ⟨h14,h8,h10,ht',hthin⟩ := draw_small D
  obtain ⟨hl,hlR,_,_,hRL,hwR,hwL⟩ := D.geometry
  have hv := validCellParams_iff_cellParams.mpr hp
  have hr0 := zero_lt_one.trans_le D.spin.hR
  let v : Sites d L := shiftToSite z.1.1
  have hvq (i) : (v i).val < q := by
    unfold v shiftToSite
    rw [ZMod.val_natCast_of_lt ((z.1.1 i).isLt.trans_le (Nat.le_of_dvd (NeZero.pos L) D.divides))]
    exact (z.1.1 i).isLt
  have sep : JointState.Separated R w I B := GlueAverage.separated hp hr0 D.gap_le hi hB
  let A := ExteriorBoxes.snapped hv O v z.1.2 hi
  let A' := ExteriorBoxes.snapped hv (outerSet (gap R w) O) v z.2 hB
  let s := A.side τ hψ
  let r := A'.side τ hφ
  let kc := Crude.dyadicCutoff ς ζ R
  let Q := qCube s R ζ ς kc q
  let Y := badCharge s K η q
  let H := HotCubes.hotCubes d q R O Q Y
  obtain ⟨hi',hb'⟩ := draw_surfaces hq hp D.divides D.spin.hR (by linarith only [hw])
    hlR D.scale hS z hz
  obtain ⟨i,hiCost⟩ := hselect ((le_max_right _ _).trans hR) hη hμ D K K' A A' s r H sep
    (hotCubes_subset_surfaceCubes ..) hi' hb' hτ h₁ h₂
  have hcap : μ ≤ kappaConst d + 1 := by linarith only [(abs_le.mp D.close).2]
  have h := hhot ((le_max_left _ _).trans hR) hA hmin ht hU g hg haZ hr k hk
    D.nonneg hcap h14 h8 D.divides D.size hv S hS v hvq z.1.2 f f' s r D.spin K K'
    (SpinGrid.spin_unit w i) sep hf hf' hτ h₁ h₂ h10 ht' hthin hRL hwR hwL A.boxes A'.boxes
  refine (price_add h hiCost).trans_eq ?_
  rw [← add_assoc _ (priceAfterCut s K O H ς ζ η q)]
  rfl

end ExactHubbard.Coherent
