-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DrawAverage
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
variable {q b n j : ℕ} {μ : ℝ} {O : Region d L} {a : V d L → Occupation d L → ℝ}

def measuredCharge (hq : 2 ≤ q) (hp : CellParams L b l) (K K' : Cells d L R w)
    (O : Region d L) (C₀ ε ς ζ η τ : ℝ) (hg : ∀ x, g x * g x = 1)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (a t)) (ψ : Recorded d L n) (φ : Recorded d L j)
    (hn : ∀ z : GlueAverage.Draw d L q b l,
      (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) :=
  (draws d L hq b l).mean fun z =>
    (Outside.unifSiteLaw d L).mean fun t =>
      drawCharge hp K K' O C₀ ε ς ζ η τ (counted_unit hg ψ)
        (counted_unit hg (movedRecord φ (hu t))) z (hn z).1 (hn z).2

set_option maxHeartbeats 2400000 in
/-- Both surface laws and the reference translations are averaged.
The price uses only recorded projected states. -/
theorem joined_average (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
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
    ∀ (ho : O.Nonempty) (ho' : Oᶜ.Nonempty) {f f' : Ensemble d L}
      {ψ : Recorded d L n} {φ : Recorded d L j},
    f.RecordedBy ψ → f'.RecordedBy φ → 0 < τ →
    ∀ {a : V d L → Occupation d L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := d) t (a t))
      {M δ' : ℝ}, 0 ≤ M → δ' ∈ Set.Icc (0:ℝ) 1 → seaBulkDefect d L R μ + 2*ε + p ≤ M →
    f'.energy Z U a₀ m Finset.univ 0 ≤ (-p+δ')*volume d U L →
    -p * ρ.mean (vol d R) - δ' * volume d U L ≤
      ρ.mean (denseRhs f Z U a₀ m ε (272*d.toNat) k) +
      measuredCharge hq hp K K' O C₀ ε ς ζ η τ hg.sq_one hu ψ φ (D.nonempty hp hS ho ho') +
      (walls d C₀ / R + M * shellCoeff d * w) * area q R O := by
  obtain ⟨e,δ,b₀,he,hδ,hb₀,h⟩ := Coherent.draw_bound d hw hς hs hζ hζw
  refine ⟨e,δ,b₀,he,hδ,hb₀,?_⟩
  intro L q b l n j _ R U m C₀ ε p a₀ η τ b₁ hR hη Z hA hmin ht hU g hg haZ hr k hk μ
    hμ D K K' hq hp S hS O ρ ho ho' f f' ψ φ hf hf' hτ a hu M δ' hM hδ' hcap hφ
  have hn := D.nonempty hp hS ho ho'
  let E (z : GlueAverage.Draw d L q b l) (t : V d L) :=
    drawCharge hp K K' O C₀ ε ς ζ η τ (counted_unit hg.sq_one ψ)
      (counted_unit hg.sq_one (movedRecord φ (hu t))) z (hn z).1 (hn z).2
  refine surface_average hA hmin hr hq hp D.divides D.size D.spin.hR (by linarith only [hw])
    D.geometry.2.1 D.scale hS hδ' hφ k E hM hcap ?_
  intro z hz t
  exact h hR hη hA hmin ht hU hg haZ hr k hk hμ D K K' hq hp S hS
    (counted_unit hg.sq_one ψ) (counted_unit hg.sq_one (movedRecord φ (hu t)))
    (records_sectors hf g) (record_shift t (hu t) hf' g) hτ
    (byNumber_mixture _) (byNumber_mixture _) z hz (hn z).1 (hn z).2

end ExactHubbard.Coherent
