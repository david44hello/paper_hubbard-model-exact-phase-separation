-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideTrial
public import ExactHubbard.PhysicalHot
public import SquareTJ.WideHotEnergy2D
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

set_option maxHeartbeats 3000000 in
/-- Convert the wide projected energy estimate into the physical comparison for
one shift and two arbitrary finite registers. -/
theorem wide_physical (M : ℝ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ {L : ℕ} [NeZero L] {R w U m C₀ ε p a₀ b₀ : ℝ}, R₀ ≤ R →
    ∀ {Z : Interaction .d2}, AllowedAt Z L U C₀ b₀ ε m → Lowest Z U a₀ m L p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ (g : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) g →
      |a₀ - exchangeDensity 2| ≤ ε → R = polaronR .d2 U →
    ∀ k : V .d2 L → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope .d2 U m C₀
    μ ≤ M →
    ∀ {q b l : ℕ}, 14 * R ≤ (q : ℝ) → 8 * l ≤ q → q ∣ L → 2 * q < L → CellSurface.CellParams L b l →
    ∀ (S : Region .d2 L), S ⊆ corners .d2 L q →
    ∀ (v : Sites .d2 L) (a : CellSurface.PartDraw .d2 L b l),
    let O := S.biUnion (cube q)
    ∀ {I J : Region .d2 L}, I = CellSurface.snappedBoundary b l O v a →
    ∀ {τ ς ζ η : ℝ} {kc : ℕ} {P P' : Finset (Region .d2 L)}
      {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
      {κ κ' : Type} [Fintype κ] [Fintype κ'] (s : Side I τ P ι κ) (r : Side J τ P' ι' κ')
      (A : WideSpinScales L R w ς ζ η kc) (K K' : Cells .d2 L R w) {u : Spinor} (hu : sq2 u = 1)
      (gap : Wide R (2 * w) I J) (Q B : Sites .d2 L → ℝ) (E₀ : ℝ)
      (F F' : Finset (Region .d2 L)),
      JointState.Separated R w I J → 0 < τ → SectorMixture s.wave → SectorMixture r.wave →
      4 * ζ + 1 / R ≤ 1 → 0 ≤ μ → R ≤ L → 64 ≤ w * R → w * R ≤ 32 * L → Boxes l F → Boxes l F' →
      (F : Set (Region .d2 L)).PairwiseDisjoint id → (F' : Set (Region .d2 L)).PairwiseDisjoint id →
      let H := hotCubes .d2 q R O Q B
      (∀ new : Output .d2 L, Modification (collar A K K' s r hu gap) F F' K q H μ 0 new →
        nearHops R ζ I new + JointHotCut.hops (boundary .d2 L I) new ≤ E₀) →
      Integrable (hotCost s K l q kc ς ζ η μ u H F) (readMeasure I τ P ι) →
      ∀ {f f' : Ensemble .d2 L}, Records g f s.wave → Records g f' r.wave →
      (∀ z : Sites .d2 L, ∀ i, ((planes .d2 I (cube q z) i).card:ℝ) ≤ 4*(Dim.d2.toNat:ℝ)) →
      margin (d := .d2) U p C₀ ε k I J ≤
        f.energy Z U a₀ m I k + chargeEdge U f I +
        (f'.energy Z U a₀ m J 0 + chargeEdge U f' J) +
        ((areaCost .d2 M + hotArea .d2 C₀ ε) * ((q:ℝ)/R) * H.card + R^2 * E₀ +
          (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
          (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
            (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') +
          bulkError R μ I J + bondFee .d2 R I J) := by
  obtain ⟨R₀,hR₀,hw⟩ := wide_modified_energy M
  refine ⟨R₀,hR₀,?_⟩
  intro L _ R w U m C₀ ε p a₀ b₀ hR Z hA hmin ht hU g hg ha hr k hk μ hcap q b l hq hl hd hL hp
    S hS v a O I J hI τ ς ζ η kc P P' ι ι' _ _ _ _ κ κ' _ _ s r A K K' u hu gap Q B E₀ F F'
    sep hτ h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF' H hnear hint f f' hf hf' hpl
  obtain ⟨new,_,_,hmod,henergy⟩ := hw (κ := κ) (κ' := κ') hR hcap hq hl hd hL hp S hS v a hI
    s r A K K' hu gap 0 Q B E₀ F F' sep hτ h₁ h₂ hz hμ hRL hwR hwL hb hb' hF hF' hnear hint
  let T := hotBoundary .d2 R q I H
  let E := areaCost .d2 M * ((q : ℝ) / R) * (H.card : ℝ) + R ^ 2 * E₀ +
    (∫ ω, hotCost s K l q kc ς ζ η μ u H F ω ∂readMeasure I τ P ι) +
    (∫ ω, sideWideCost r I J R w ς ζ μ (freeRate .d2 l) kc u (r.nonfull K' η)
      (r.mNonfull K' η) F' ω ∂readMeasure J τ P' ι') + bulkError R μ I J + wallCost R I J
  have hl₁ := hp.l_pos
  have hq' : 1 ≤ q := by omega
  have hc := wide_clip_compare (glue (forced (collar A K K' s r hu gap) K q H) F F' μ)
    hA hmin ha hU (by omega) k hk (torus_bipartite 2 L ht.2) hg (f := f) (f' := f')
    hf hf' hr hτ () T new hmod.resolves hmod.realFirst hmod.realSecond E (by
      change surfaceEnergy .d2 R μ Finset.univ new ≤
        surfaceEnergy .d2 R μ I s.wave + surfaceEnergy .d2 R μ J r.wave + E
      unfold E
      linarith only [henergy])
  have hv := lostSites_hotBoundary_vol_le hq' (by omega) hL A.hR hq hpl H
  have hvol : regionVol (d := .d2) U (lostSites .d2 R T I) = vol .d2 R (lostSites .d2 R T I) := by
    rw [hr]; rfl
  have hprice := mul_le_mul_of_nonneg_left (hvol.trans_le hv)
    (clipCost_nn .d2 hA.positive.le hA.small.1)
  apply hc.trans
  apply add_le_add_right
  apply (add_le_add_right hprice E).trans_eq
  unfold E hotArea JointHotCut.wallCost bondFee
  rw [show Dim.d2.toNat - 1 = 1 from rfl,pow_one]
  ring

end ExactHubbard.Coherent
