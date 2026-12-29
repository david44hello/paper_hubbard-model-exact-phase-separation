-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ClipCompare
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
variable {d : Dim} {L l : ℕ} [NeZero L] {U C₀ ε p a₀ μ D : ℝ}
  {Z : Interaction d} {g : TJConf (V d L) → ℝ} {f f' : Ensemble d L}
  {R w ς τ ζ η : ℝ} {kc : ℕ} {I B : Region d L}
  {P P' : Finset (Region d L)} {ι ι' κ κ' : Type}
  [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] [Fintype κ] [Fintype κ']

def hotMean (s : Side I τ P ι κ) (r : Side B τ P' ι' κ')
    (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w) {u : Spinor} (hu : sq2 u = 1)
    (sep : JointState.Separated R w I B) (q l : ℕ) (H : Region d L) (m : ℝ) :=
  let C := A.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
  let X := JointHotCut.forced C K q H
  ∫ ω, JointHotCut.leftCost X (hotBoundary d R q I H) ζ m (freeRate d l) ω ∂readMeasure I τ P ι

def hotArea (d : Dim) (C₀ ε : ℝ) :=
  clipCost d C₀ ε * hotSlabVolConst d * (4 * d.toNat)

set_option maxHeartbeats 2200000 in
theorem hot_draw (h : AllowedAt Z L U C₀ D ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε) (hU : 300000 ≤ U)
    (k : V d L → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) (U/4))
    (hbip : Bipartite (torusGraph d.toNat L))
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hR : R = polaronR d U)
    (A : SpinScales d L R w ς ζ η kc) (K K' : Cells d L R w)
    (s : Side I τ P ι κ) (r : Side B τ P' ι' κ')
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    {u : Spinor} (hu : sq2 u = 1)
    (hl₁ : 1 ≤ l) (hsize : 2*l+2 ≤ L) (hb : Boxes l P) (hb' : Boxes l P')
    (hτ : 0 < τ) (h₂ : SectorMixture r.wave)
    (hm : 0 ≤ reducedSlope d U μ C₀) (hRL : R ≤ L) (hwR : 64 ≤ w*R)
    (hwL : w*R ≤ 32*L) (sep : JointState.Separated R w I B)
    (hz : 4*ζ+1/R ≤ 1) (q : ℕ) (hq : 1 ≤ q) (h2q : 2*q < L) (h14 : 14*R ≤ q)
    (hpl : ∀ z : Sites d L, ∀ i, ((planes d I (cube q z) i).card:ℝ) ≤ 4*(d.toNat:ℝ))
    (H : Region d L) (E₀ : ℝ) (old new : JointHotCut.Output d L) :
    let m := reducedSlope d U μ C₀
    let C := A.collar K K' s r hu (SpinScales.gap_of_separated s r sep)
    JointHotCut.Modification C K q H m 0 old new →
    JointHotCut.interiorBoundary R m ζ I new ≤ surfaceEnergy d R m I s.wave + E₀ →
    margin (d := d) U p C₀ ε k I B ≤
      f.energy Z U a₀ μ I k + chargeEdge U f I +
      (f'.energy Z U a₀ μ B 0 + chargeEdge U f' B) +
        (E₀ + hotArea d C₀ ε * ((q:ℝ)/R)^(d.toNat-1) * H.card +
          hotMean s r A K K' hu sep q l H m + sideMean r I B K' u ς η m kc l +
          bulkError R m I B + bondFee d R I B) := by
  intro m C hnew hi
  let S := hotBoundary d R q I H
  let V₀ := lostSites d R S I
  let X := hotMean s r A K K' hu sep q l H m
  let Y := sideMean r I B K' u ς η m kc l
  let E := E₀ + X + Y + bulkError R m I B + JointHotCut.wallCost R I B
  obtain ⟨_,_,hcost⟩ := JointHotCut.marginal C K q H m 0 hl₁ hsize hb hb' hτ h₂ hz hm hRL hwR hwL sep
    (JointHotCut.variation K q H A K' s r hu (SpinScales.gap_of_separated s r sep) hwR) hnew
  have hE : surfaceEnergy d R m Finset.univ new ≤
      surfaceEnergy d R m I s.wave + surfaceEnergy d R m B r.wave + E := by
    change surfaceEnergy d R m Finset.univ new ≤ JointHotCut.interiorBoundary R m ζ I new +
      surfaceEnergy d R m B r.wave + X + Y + bulkError R m I B + JointHotCut.wallCost R I B at hcost
    unfold E
    linarith only [hi,hcost]
  have hc := clip_compare ((JointHotCut.forced C K q H).glue m) h hl ha hU (by omega) k hk hbip hg
    (f := f) (f' := f') hf hf' hR hτ () S new hnew.resolves hnew.realFirst hnew.realSecond E hE
  have hv : vol d R V₀ ≤ hotSlabVolConst d * (4*d.toNat) * ((q:ℝ)/R)^(d.toNat-1) * H.card :=
    lostSites_hotBoundary_vol_le hq (by omega) h2q A.hR h14 hpl H
  have hvol : regionVol (d := d) U V₀ = vol d R V₀ := by rw [hR]; rfl
  have hp := mul_le_mul_of_nonneg_left (hvol.trans_le hv) (clipCost_nn d h.positive.le h.small.1)
  apply hc.trans
  apply add_le_add_right
  apply (add_le_add_right hp E).trans_eq
  unfold E X Y hotArea JointHotCut.wallCost bondFee
  ring

end ExactHubbard.Coherent
