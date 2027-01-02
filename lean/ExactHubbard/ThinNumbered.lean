-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinDraw
public import ExactHubbard.UniformPrices
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent.Thin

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
variable {q b n j : ℕ} {μ : ℝ} {O : Region d L} {a : V d L → Occupation d L → ℝ}


open FixedU.Selected
def thinMean (T : Choice d L b l) (hq : 2 ≤ q) (hp : CellParams L b l) (K K' : Cells d L R w)
    (O : Region d L) (C₀ ε ς ζ η τ : ℝ) (hg : ∀ x, g x * g x = 1)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (a t)) (ψ : Recorded d L n) (φ : Recorded d L j)
    (hn : ∀ z : GlueAverage.Draw d L q b l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) :=
  (draws d L hq b l).mean fun z =>
    (Outside.unifSiteLaw d L).mean fun t =>
      drawCharge T hp K K' O C₀ ε ς ζ η τ (projected_unit hg ψ)
        (projected_unit hg (movedRecord φ (hu t))) z (hn z).1 (hn z).2

set_option maxHeartbeats 2400000 in
/-- Both surface laws and the reference translations are averaged.
The price uses only recorded projected states. -/
theorem numbered_average (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
    ∀ {L q b l n j : ℕ} [NeZero L] {R U m C₀ ε p a₀ η τ b₁ : ℝ},
      R₀ ≤ R → η ≤ η₀ →
    ∀ {Z : Interaction d}, AllowedAt Z L U C₀ b₁ ε m → Lowest Z U a₀ m L p →
      IsEvenTorusSize L → 300000 ≤ U →
    ∀ {g : TJConf (V d L) → ℝ} (hg : IsLocalGauge (torusGraph d.toNat L) g),
      |a₀ - exchangeDensity d.toNat| ≤ ε → R = polaronR d U →
    ∀ k : V d L → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope d U m C₀
    |μ-kappaConst d| ≤ δ →
    ∀ (D : DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R))
      (K K' : Cells d L R w) (hq : 2 ≤ q) (hp : CellParams L b l)
      (S : Region d L) (hS : S ⊆ corners d L q),
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq b l O
    ∀ T : Choice d L b l, OnSurface T q O →
    ∀ (ho : O.Nonempty) (ho' : Oᶜ.Nonempty) {f f' : Ensemble d L}
      {ψ : Recorded d L n} {φ : Recorded d L j},
    f.RecordedBy ψ → f'.RecordedBy φ → 0 < τ →
    ∀ {a : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (a t))
      {M δ' : ℝ}, 0 ≤ M → δ' ∈ Set.Icc (0:ℝ) 1 → seaBulkDefect d L R μ + 2*ε + p ≤ M →
    f'.energy Z U a₀ m Finset.univ 0 ≤ (-p+δ')*volume d U L →
    -p * ρ.mean (vol d R) - δ' * volume d U L ≤
      ρ.mean (denseRhs f Z U a₀ m ε (272*d.toNat) k) +
      thinMean T hq hp K K' O C₀ ε ς ζ η τ hg.sq_one hu (numbered ψ) (numbered φ) (D.nonempty hp hS ho ho') +
      (walls d C₀ / R + M * shellCoeff d * w) * area q R O := by
  obtain ⟨e,δ,b₀,he,hδ,hb₀,h⟩ := Thin.draw_bound d hw hς hs hζ hζw
  refine ⟨e,δ,b₀,he,hδ,hb₀,?_⟩
  intro L q b l n j _ R U m C₀ ε p a₀ η τ b₁ hR hη Z hA hmin ht hU g hg haZ hr k hk μ
    hμ D K K' hq hp S hS O ρ T hT ho ho' f f' ψ φ hf hf' hτ a hu M δ' hM hδ' hcap hφ
  have hn := D.nonempty hp hS ho ho'
  let E (z : GlueAverage.Draw d L q b l) (t : V d L) :=
    drawCharge T hp K K' O C₀ ε ς ζ η τ (projected_unit hg.sq_one (numbered ψ))
      (projected_unit hg.sq_one (movedRecord (numbered φ) (hu t))) z (hn z).1 (hn z).2
  refine surface_average hA hmin hr hq hp D.divides D.size D.spin.hR (by linarith only [hw])
    D.geometry.2.1 D.scale hS hδ' hφ k E hM hcap ?_
  intro z hz t
  exact h hR hη hA hmin ht hU hg haZ hr k hk hμ D K K' hq hp S hS T hT
    (projected_unit hg.sq_one (numbered ψ)) (projected_unit hg.sq_one (movedRecord (numbered φ) (hu t)))
    (numbered_records hf g) (numbered_shift (hu t) hf' g) hτ
    (numbered_sectors ψ _) (by rw [numbered_moved]; exact numbered_sectors _ _) z hz (hn z).1 (hn z).2

lemma price_uniform (T : Choice d L b l) (hq : 2 ≤ q) (hp : CellParams L b l) (K K' : Cells d L R w)
    (O : Region d L) (C₀ ς ζ η τ : ℝ) (hg : ∀ x, g x * g x = 1)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (a t)) (ψ : Recorded d L n) (φ : Recorded d L j)
    (hn : ∀ z : GlueAverage.Draw d L q b l,
      (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) (hr : 0 < R) (he : ε ≤ 1) :
    thinMean T hq hp K K' O C₀ ε ς ζ η τ hg hu ψ φ hn ≤
    thinMean T hq hp K K' O C₀ 1 ς ζ η τ hg hu ψ φ hn := by
  apply Law.mean_le
  intro z _
  apply Law.mean_le
  intro t _
  unfold drawCharge
  exact add_le_add (price_monotone _ _ _ _ _ _ _ _ _ hr he) le_rfl

end ExactHubbard.Coherent.Thin
