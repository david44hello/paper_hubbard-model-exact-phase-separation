-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarTest
public import ExactHubbard.PlanarUpper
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
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open Join Restore
variable {e d v σ C₀ U ε x y μ ξ cT cp δ C₁ Cw r : ℝ}
    {D : WeakExchange.Grid .d2 L q}
    {K : Cells .d2 L (polaronR .d2 U) w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

set_option maxHeartbeats 3600000 in
theorem planar_comparison {Z : Interaction .d2} {P : Contacts Z U b}
    (A : HighState P C₀ ε σ e (shellLimit .d2 w) B y L)
    (hq : 2 ≤ q)
    (H : RefSetup D W K (kappaConst .d2) μ τ η cT c₀ d δ e ξ (2*B) v)
    (M : RefMesh L p l q W (polaronR .d2 U) μ τ w η cT c₀ d δ e)
    (M' : RefMesh L p₁ l₁ q W (polaronR .d2 U) μ τ w η cT c₀ d δ e)
    (hcb : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ T)
    (hb : 0 < b) (hv : 0 ≤ v) (hv' : v ≤ b*rhoStarConst .d2)
    (hη : 2*η ≤ b*rhoStarConst .d2) (hfee : 2*Cw*v ≤ 1/w) (hy : y ≤ x/2)
    (hw : 24 ≤ w) (hr : 2 ≤ polaronR .d2 U) (hr' : CrudeApply.occR .d2 ≤ polaronR .d2 U)
    (hs : 1000*w ≤ (q:ℝ)/polaronR .d2 U) (hsmall : (l:ℝ) ≤ polaronR .d2 U)
    (hwall : 2 * walls .d2 C₀ * w ≤ polaronR .d2 U)
    (hz : ζ = (1/100)/w) (ha : 0 ≤ a) (hc : 0 ≤ c) (hrate : 0 ≤ r)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) (h₂ : 0 ≤ C₂)
    (hprice : Rates C₁ Cw a c r B C C₂ w (1/100) ζ E F G)
    (hav : AtSum L l q kc hq C₀ (polaronR .d2 U) w ς ζ θ a c r σ)
    (hstrip : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       ∀ Q ∈ corners .d2 L q, ∀ {j : ℕ} (f : Family (Fin j) L), nsq f = 1 →
       StripPrice hq p p₁ l l₁ kc W ς ζ (polaronR .d2 U) C Y Q f)
    (hlab : ∀ Y : Region .d2 L, EitherSurface (polaronR .d2 U) w q Y →
       (∀ u : Placement L q p l, (snap Y u).Nonempty) →
       ∀ Q ∈ corners .d2 L q, ∀ {j : ℕ} (f : Family (Fin j) L), nsq f = 1 →
       LabelPrice hq p l K τ η θ E F G Y Q f) :
    Comparison P ε C₁ Cw C₂ τ η x hq p p₁ l l₁ W K := by
  unfold Comparison
  intro R g u hg hu k hk S hS O π ho ho' j X ψ hX
  have hw0 : 0 < w := by linarith only [hw]
  have hR := zero_lt_one.trans_le H.radius
  have hL := H.big
  obtain ⟨hg1,hg2,hg3,hg4,hg5⟩ := gap_bounds H.radius (by linarith : 4 ≤ w) hsmall hs
  have hn := both_nonempty M.cells D.divides hg1 hg2 hS ho ho'
  have hgap0 : (0:ℝ) ≤ (gap (polaronR .d2 U) w:ℝ) := by positivity
  have hπ : SurfaceLaw .d2 R w 10 q O π := (cornerCubeUnion_quartic_surfaceLaw
    M.cells D.divides (by omega) (by push_cast at hg5; linarith only [hg5,hgap0]) hS).1
  have hM : 0 ≤ shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  have hjoin := hav K H.grid H.offset p M.cells (by omega) H.radius hsmall (Nat.le_ceil _)
    hg3 hg4 S hS hn A.allowed A.lowest A.large g hg A.bulk rfl k hk A.slope
    hM A.ξsmall A.sea hX A.recorded hu A.physical
  have hrefer := price_reference A rfl H M M' hcb hb hv hv' hη hg hu
  have hfr : 1/w ≤ fringe/w := by
    apply div_le_div_of_nonneg_right _ hw0.le
    unfold fringe
    linarith only [shellCoeff_pos .d2]
  have hpay := pay (numbered A.r) hg hu
    (projected_unit (d := .d2) (g := g) (L := L) hg.sq_one (numbered ψ))
    (A.load hg) hq D.divides (by omega) hw hr hr' hs (by norm_num : (0:ℝ) < 1/100)
    (by norm_num) hz ha hc hrate hC hB hE hF hG h₂ hπ ⟨S,hS,rfl⟩ hn hstrip hlab hprice
    hfr (by positivity) hv hv hrefer
  have ha0 : 0 ≤ π.mean (vol .d2 R) :=
    Finset.sum_nonneg fun I _ => mul_nonneg (π.nonnegative _) (by unfold vol; positivity)
  have hvol : π.mean (vol .d2 R) ≤ volume .d2 U L :=
    (π.mean_le fun I _ => GlueAverage.vol_mono hR I).trans_eq
      ((π.mean_const _).trans (GlueAverage.vol_univ .d2 L R))
  have hadj := adjust_comparison ha0 hvol (wall_fee .d2 hw0 hR hwall) (area_nonneg q hR O)
    A.ξsmall.1 hy A.approx hjoin
  exact hadj.trans (add_le_add le_rfl (hpay.trans (interface_le hfee hR W K _)))

end PlanarCost

end ExactHubbard.Coherent
