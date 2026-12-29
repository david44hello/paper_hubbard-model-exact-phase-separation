-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WidePhysical
public import FixedU.WideGeometry
public import SquareTJ.WideNearCollar2D
public import SquareTJ.WideJoinLocalDefs2D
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

open MeasureTheory Join Restore Whitney HotCubes CrudeApply.Strip
open WeakExchange.Geometry WeakExchange.CellSurface
open WeakExchange.JointHotCut (Output areaCost wallCost nearHops hops)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.Wide.Hot
open HubbardTexture (sq2)
open scoped ComplexOrder
open SquareTJ.Wide.Local SquareTJ.Wide.SingleLocal SquareTJ.WideStrip2D
open SquareTJ.Wide.Near

lemma shiftSite_val_lt {L q : ℕ} [NeZero L] (hqL : q ≤ L) (t : ShiftDraw .d2 q) (i : Fin Dim.d2.toNat) :
    (shiftSite (L := L) t i).val < q := by
  dsimp [CellSurface.shiftSite]
  rw [ZMod.val_natCast_of_lt ((t i).isLt.trans_le hqL)]
  exact (t i).isLt

set_option maxHeartbeats 3200000 in
/-- **Energy of the joined state of one draw**, with one direction for both sides. -/
theorem wide_direction (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L q p l kc T : ℕ} [NeZero L] [NeZero p] {R w ς ζ θ b U m C₀ ε p₀ a₀ b₀ : ℝ},
      R₀ ≤ R →
    ∀ {Z : Interaction .d2}, AllowedAt Z L U C₀ b₀ ε m → Lowest Z U a₀ m L p₀ →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      |a₀ - exchangeDensity 2| ≤ ε → R = polaronR .d2 U →
    ∀ k : V .d2 L → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope .d2 U m C₀
    μ ≤ M → 0 ≤ μ → WideSpinScales L R w ς ζ θ kc → ζ ≤ 1 / 100 → 2 ≤ R →
      4 * ζ + 1 / R ≤ 1 → 1 ≤ 5 * ζ * R →
      ∀ (hp : CellParams L p l) (h2l : 2 * l ≤ L), 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L →
      10 * w * R + 6 * (l : ℝ) ≤ q → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L →
      8 * w * R + 4 * R + 4 * l ≤ T + (3 : ℝ) →
      ∀ (S : Region .d2 L), S ⊆ corners .d2 L q → ∀ (K : Cells .d2 L R w)
        {κ κ' : Type} [Fintype κ] [Fintype κ']
        (f : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ)
        (g : TJConf (Sites .d2 L) → EuclideanSpace ℂ κ') (hf : nsq f = 1) (hg : nsq g = 1)
        (t : ShiftDraw .d2 q) (P P' : PartDraw .d2 L p l),
      let O := S.biUnion (cube q)
      let I := snappedBoundary p l O (shiftSite t) P
      let J := snappedBoundary p l (outerSet T O) (shiftSite t) P'
      ∀ (hI : I.Nonempty) (hJ : J.Nonempty), ExceptionMap.Localized R w q O J →
      let E := exteriorBoxesOfPartDraw hp h2l P hI (snappedBoundary_cells hp h2l O (shiftSite t) P)
      let E' := exteriorBoxesOfPartDraw hp h2l P' hJ
        (snappedBoundary_cells hp h2l (outerSet T O) (shiftSite t) P')
      let s := E.noRead 1 hf
      let r := E'.noRead 1 hg
      let Q := fun z => ∑ i, crudeQ2DC ς ζ R kc P I (cube q z) (fun x => f x i)
      let B := cubeB (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
      let H := hotCubes .d2 q R O Q B
      (∀ i, Integrable (hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H E.family)
        (readMeasure I 1 ∅ ↥E.family)) →
      (SpinGrid.law w).mean (fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H
          E.family ω ∂readMeasure I 1 ∅ ↥E.family) ≤
        (∑ z ∈ H, hotAreaPrice s K q θ z) + ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z →
      (SpinGrid.law w).mean (fun i => ∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc
          (SpinGrid.spin w i) (r.nonfull K θ) (r.mNonfull K θ) E'.family ω
          ∂readMeasure J 1 ∅ ↥E'.family) ≤
        R ^ 2 * (∫ ω, sideWideStrip r R ζ ς kc ω ∂readMeasure J 1 ∅ ↥E'.family) +
          ∑ z ∈ surfaceCubes .d2 q O, coldPrice r K q θ b z →

      SectorMixture s.wave → SectorMixture r.wave →
      ∀ {X Y : Ensemble .d2 L}, Records v X s.wave → Records v Y r.wave →
      (∀ z, Integrable (fun ω => wideLocal s ω ς ζ R kc (cube q z))
        (readMeasure I 1 ∅ ↥E.family) ∧
        (∫ ω, wideLocal s ω ς ζ R kc (cube q z) ∂readMeasure I 1 ∅ ↥E.family) ≤ Q z) →
      R ^ 2 * (∫ ω, sideWideStrip r R ζ ς kc ω ∂readMeasure J 1 ∅ ↥E'.family) ≤
        ∑ z ∈ surfaceCubes .d2 q O, R ^ 2 * ∑ i, crudeQ2DC ς ζ R kc P' J (cube q z) (fun x => g x i) →
      margin (d := .d2) U p₀ C₀ ε k I J ≤
        X.energy Z U a₀ m I k + chargeEdge U X I +
        (Y.energy Z U a₀ m J 0 + chargeEdge U Y J) +
          ((areaCost .d2 M + hotArea .d2 C₀ ε) * ((q : ℝ) / R) * (H.card : ℝ) +
            R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) +
            ((∑ z ∈ H, hotAreaPrice s K q θ z) +
              ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z)) +
          (∑ z ∈ surfaceCubes .d2 q O, (R ^ 2 * (∑ i, crudeQ2DC ς ζ R kc P' J (cube q z) (fun x => g x i)) +
            coldPrice r K q θ b z)) +
          bulkError R μ I J + bondFee .d2 R I J := by
  obtain ⟨R₀, hR₀, hmain⟩ := wide_physical M
  refine ⟨R₀, hR₀, ?_⟩
  intro L q p l kc T _ _ R w ς ζ θ b U m C₀ ε p₀ a₀ b₀ hR Z hA hmin ht hU v hv ha hrU k hk μ hμM hμ A hζ hR2 hz hz5 hp h2l h14 h8 hd h2q hcol hRL
    hwR hwL hgap S hS K κ κ' _ _ f g hf hg t P P' O I J hI hJ hloc E E' s r Q B H hint hFm hGm h₁ h₂ X Y hX hY hlocal hstrip
  have hr : 0 < R := by linarith
  have hw : 24 ≤ w := A.hw
  have hqL : q ≤ L := by omega
  have hq : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
  have hl1 : 1 ≤ l := (validCellParams_iff_cellParams.mpr hp).l_pos
  have hsep : JointState.Separated R w I J := draw_separated hp O (shiftSite t) P P' hI hJ hr hgap
  let F := fun i => ∫ ω, hotCost s K l q kc ς ζ θ μ (SpinGrid.spin w i) H E.family ω
    ∂readMeasure I 1 ∅ ↥E.family
  let G := fun i => ∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc (SpinGrid.spin w i)
    (r.nonfull K θ) (r.mNonfull K θ) E'.family ω ∂readMeasure J 1 ∅ ↥E'.family
  obtain ⟨i, _, hi⟩ := TruncatedPair.Law.exists_le_mean (SpinGrid.law w) (fun i => F i + G i)
  rw [Law.mean_add] at hi
  have hu := SpinGrid.spin_unit w i
  let gap := SpinScales.gap_of_separated s r hsep
  let C := collar A K K s r hu gap
  let T := 2*nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z
  have hnear (new : Output .d2 L) (hnew : Modification C E.family E'.family K q H μ 0 new) :
      nearHops R ζ I new + JointHotCut.hops (boundary .d2 L I) new ≤ T := by
    exact wide_near_le (glue (forced C K q H) E.family E'.family μ) 0 zero_lt_one h₂
      hq hd hR2 A.hζ hζ hz hz5 A.upper
      (snapped_localization hp hq h2q hcol O (shiftSite t) (shiftSite_val_lt hqL t) P) K Q B
      (fun z _ => (hlocal z).1) (fun z _ => (hlocal z).2) hnew.resolves
  have hpl := JointHotCut.snapped_planes hq hd h8 (validCellParams_iff_cellParams.mpr hp) hS (shiftSite t) P
  rw [GlueAverage.snapped_eq] at hpl
  have hE := hmain hR hA hmin ht hU v hv ha hrU k hk hμM h14 h8 hd h2q hp S hS
    (shiftSite t) P rfl s r A K K hu gap Q B T E.family E'.family hsep zero_lt_one h₁ h₂
    hz hμ hRL hwR hwL E.boxes E'.boxes E.disjoint E'.disjoint hnear (hint i)
    (f := X) (f' := Y) hX hY hpl
  have hsum : F i + G i ≤ ((∑ z ∈ H, hotAreaPrice s K q θ z) +
        ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z) +
      (∑ z ∈ surfaceCubes .d2 q O, R ^ 2 * (∑ i, crudeQ2DC ς ζ R kc P' J (cube q z) (fun x => g x i)) +
        ∑ z ∈ surfaceCubes .d2 q O, coldPrice r K q θ b z) :=
    hi.trans (add_le_add hFm (hGm.trans (add_le_add hstrip le_rfl)))
  rw [Finset.sum_add_distrib]
  change margin (d := .d2) U p₀ C₀ ε k I J ≤
    X.energy Z U a₀ m I k + chargeEdge U X I +
    (Y.energy Z U a₀ m J 0 + chargeEdge U Y J) +
      ((areaCost .d2 M + hotArea .d2 C₀ ε) * ((q:ℝ)/R) * H.card + R^2 * T +
        F i + G i + bulkError R μ I J + bondFee .d2 R I J) at hE
  unfold T at hE
  linarith only [hE,hsum]

end ExactHubbard.Coherent
