-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideEstimate
public import ExactHubbard.PinNumber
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

namespace PlanarCost
open MeasureTheory Join Restore Whitney HotCubes CrudeApply.Strip
open WeakExchange.Geometry WeakExchange.CellSurface
open WeakExchange.JointHotCut (Output areaCost wallCost nearHops hops)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.Wide.Hot
open HubbardTexture (sq2)
open scoped ComplexOrder
open SquareTJ.Wide.Local SquareTJ.Wide.SingleLocal SquareTJ.WideStrip2D
open SquareTJ.Wide.Near

open GlueAverage GluePrice

def drawsPrice {L p l q : ℕ} [NeZero L] [NeZero p] {R w : ℝ}
    (hq : 2 ≤ q) (K : Cells .d2 L R w) (O : Region .d2 L)
    (kc : ℕ) (ς ζ θ a c b : ℝ) {κ κ' : Type} [Fintype κ] [Fintype κ']
    (f : Family κ L) (g : V .d2 L → Family κ' L) :=
  (draws .d2 L hq p l).mean fun z =>
    (Outside.unifSiteLaw .d2 L).mean fun t =>
      firstCharge p l q kc K ς ζ θ a c b z.1.2 O (left O z) f +
      secondCharge p l q kc K ς ζ θ c b z.2 O (right (gap R w) O z) (g t)

def Averaged (C₀ c₀ : ℝ) : Prop :=
  ∀ ς : ℝ, 0 < ς → ς ≤ 1 / 4 →
  ∃ a c w₀ : ℝ, 0 ≤ a ∧ 1 ≤ c ∧ 24 ≤ w₀ ∧
  ∀ w : ℝ, w₀ ≤ w →
  ∃ θ b δμ : ℝ, 0 < θ ∧ 2 * θ < rhoStarConst .d2 ∧ 0 ≤ b ∧ 0 < δμ ∧
  ∀ S : ℝ, 0 < S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let ζ := c₀ / w
    ∀ (q kc : ℕ) (hq : 2 ≤ q), 1000 * w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R → 2 ^ kc ∣ q →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    2*q < L → 1 ≤ R → (l:ℝ) ≤ R →
    10*w*R ≤ (gap R w:ℝ) → (gap R w:ℝ) ≤ 11*w*R →
    8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3 →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    let O := S_O.biUnion (cube q)
    let ρ := Exterior.law hq p l O
    (∀ z : GlueAverage.Draw .d2 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) →
    ∀ {U m p₀ ε a₀ b₀ : ℝ} {Z : Interaction .d2}, AllowedAt Z L U C₀ b₀ ε m →
      Lowest Z U a₀ m L p₀ → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      |a₀ - exchangeDensity 2| ≤ ε → R = polaronR .d2 U →
    ∀ k : V .d2 L → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope .d2 U m C₀
    |μ - kappaConst .d2| ≤ δμ →
    ∀ {M δ : ℝ}, 0 ≤ M → δ ∈ Set.Icc (0:ℝ) 1 →
      seaBulkDefect .d2 L R μ + 2*ε + p₀ ≤ M →
    ∀ {n n' : ℕ} {X Y : Ensemble .d2 L} {ψ : Recorded .d2 L n} {φ : Recorded .d2 L n'},
      X.RecordedBy ψ → Y.RecordedBy φ →
    ∀ {a' : V .d2 L → Occupation .d2 L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := .d2) t (a' t)),
    Y.energy Z U a₀ m Finset.univ 0 ≤ (-p₀+δ)*volume .d2 U L →
    -p₀ * ρ.mean (vol .d2 R) - δ * volume .d2 U L ≤
      ρ.mean (denseRhs X Z U a₀ m ε (272*Dim.d2.toNat) k) +
      drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b
        (projectedFamily (numbered ψ) v)
        (fun t => projectedFamily (movedRecord (numbered φ) (hu t)) v) +
      (walls .d2 C₀ / R + M * shellCoeff .d2 * w) * area q R O

set_option maxHeartbeats 2500000 in
theorem averaged {C₀ c₀ : ℝ} (h : LocalComparison C₀ c₀) : Averaged C₀ c₀ := by
  intro ς hς hς4
  obtain ⟨a,c,w₀,ha,hc,hw₀,hmain⟩ := h ς hς hς4
  refine ⟨a,c,w₀,ha,hc,hw₀,?_⟩
  intro w hw
  obtain ⟨θ,b,d,hθ,hθ',hb,hd,h⟩ := hmain w hw
  refine ⟨θ,b,d,hθ,hθ',hb,hd,?_⟩
  intro S hs
  filter_upwards [h S hs] with R hR
  intro l ζ q kc hq hqlo hqhi hlo hhi hkq
  filter_upwards [hR q kc hq hqlo hqhi hlo hhi hkq] with L hL
  intro _ ht hqL K hK hK0 p _ hp h2q hr hl hg1 hg2 _ S₀ hS O ρ hn U m p₀ ε a₀ b₀ Z
    hZ hmin hU v hv haZ hrU k hk μ hμ M δ hM hδ hcap n n' X Y ψ φ hX hY a' hu hφ
  let f := projectedFamily (numbered ψ) v
  let g := fun t => projectedFamily (movedRecord (numbered φ) (hu t)) v
  let E := fun (z : GlueAverage.Draw .d2 L q p l) (t : V .d2 L) =>
    firstCharge p l q kc K ς ζ θ a c b z.1.2 O (left O z) f +
    secondCharge p l q kc K ς ζ θ c b z.2 O (right (gap R w) O z) (g t)
  refine surface_average hZ hmin hrU hq hp hqL h2q hr (by linarith only [hw,hw₀]) hl
    hqlo hS hδ hφ k E hM hcap ?_
  intro z _ t I J
  have hi : I = snappedBoundary p l O (CellSurface.shiftSite z.1.1) z.1.2 := snapped_eq O _ _
  have hj : J = snappedBoundary p l (outerSet (gap R w) O) (CellSurface.shiftSite z.1.1) z.2 :=
    snapped_eq _ _ _
  have hsec : SectorMixture (g t) := by
    unfold g
    rw [numbered_moved]
    exact numbered_sectors _ _
  have he := hL ht hqL K hK hK0 p hp (gap R w) hg1 hg2 S₀ hS hZ hmin hU v hv haZ hrU k hk hμ
    f (g t) (projected_unit (d := .d2) (L := L) (g := v) hv.sq_one _) (projected_unit (d := .d2) (L := L) (g := v) hv.sq_one _) z.1.1 z.1.2 z.2
    (hi ▸ (hn z).1) (hj ▸ (hn z).2) (numbered_sectors _ _) hsec
    (X := X) (Y := moved Y t) (numbered_records hX v) (numbered_shift (hu t) hY v)
  unfold E
  change margin (d := .d2) U p₀ C₀ ε k I J ≤
    X.energy Z U a₀ m I k + chargeEdge U X I +
    ((moved Y t).energy Z U a₀ m J 0 + chargeEdge U (moved Y t) J) +
    (firstCharge p l q kc K ς ζ θ a c b z.1.2 O I f +
      secondCharge p l q kc K ς ζ θ c b z.2 O J (g t) +
      bulkError R μ I J + bondFee .d2 R I J)
  rw [hi,hj]
  exact he

end PlanarCost

end ExactHubbard.Coherent
