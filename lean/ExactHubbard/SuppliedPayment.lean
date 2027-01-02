-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarReserve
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
open Join Restore
variable {L p p₁ q l l₁ kc n j : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B δ : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {C₁ Cw H u v r : ℝ}

set_option maxHeartbeats 3000000 in
/-- The reference state is supplied. Neither a bound for its bad
fraction nor a filling condition is used. -/
theorem supplied_pay {a' : V .d2 L → Occupation .d2 L → ℝ}
    {g₀ : TJConf (V .d2 L) → ℝ} (Ψ : Recorded .d2 L n) (Φ : Recorded .d2 L j)
    (ht : IsEvenTorusSize L)
    (hv : IsLocalGauge (torusGraph 2 L) g₀) (hsign : ∀ t, Spin.shiftSigns (d := .d2) t (a' t))
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hp₁ : CellParams L p₁ l₁) (hl₁ : 2*l₁ ≤ L)
    (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hδ : 0 ≤ δ) (hcw : 0 ≤ Cw)
    (hfee : Cw*δ*(75*B + excessFactor C₂) ≤ 1/w)
    (hTest : Tests L p₁ l₁ q W R δ)
    (hload : Reference.load R Finset.univ g₀ (numbered Φ) ≤ B*vol .d2 R (Finset.univ : Region .d2 L))
    (hq : 2 ≤ q) (hd : q ∣ L) (hL : 5*q ≤ L) (hw : 24 ≤ w)
    (hr : 2 ≤ R) (hr' : CrudeApply.occR .d2 ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hz : ζ = c₀/w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) (h₂ : 0 ≤ C₂)
    (hπ : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O))
    (hO : ∃ S ⊆ corners .d2 L q, O = S.biUnion (cube q))
    (hn : ∀ z : GlueAverage.Draw .d2 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty)
    (hstrip : ∀ Y : Region .d2 L, EitherSurface R w q Y →
       ∀ Q ∈ corners .d2 L q, ∀ {j' : ℕ} (f : Family (Fin j') L), nsq f = 1 → StripPrice hq p p₁ l l₁ kc W ς ζ R C Y Q f)
    (hlab : ∀ Y : Region .d2 L, EitherSurface R w q Y → (∀ x : Placement L q p l, (snap Y x).Nonempty) →
       ∀ Q ∈ corners .d2 L q, ∀ {j' : ℕ} (f : Family (Fin j') L), nsq f = 1 → LabelPrice hq p l K τ η θ E F G Y Q f)
    (hprice : Rates C₁ Cw a c b B C C₂ w c₀ ζ E F G) (hH : H ≤ fringe/w) :
    drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b (projectedFamily (numbered Ψ) g₀)
      (shifted hsign Φ g₀) + H*area q R O ≤
      price p p₁ l l₁ q W K O τ η C₁ Cw C₂ g₀ Ψ Φ := by
  have hr0 : 0 < R := by linarith
  have hw0 : 0 < w := by linarith
  have h4 : 4*R ≤ q := by
    linarith only [(le_div_iff₀ hr0).mp hs,mul_le_mul_of_nonneg_right hw hr0.le,hr0]
  have h4q : 4 ≤ q := by exact_mod_cast (show (4:ℝ) ≤ q by linarith)
  have hr1 : 1 ≤ R := by linarith
  let f := projectedFamily (numbered Ψ) g₀
  have hf : nsq f = 1 := projected_unit (d := .d2) (L := L) (g := g₀) hv.sq_one _
  have hpr := supplied_prices ht hv hsign Φ hB W hTest hδ hr1 h4q h4 hd hp hl hp₁ hl₁ K hk hoff τ η hload
  have he := ref_nonneg K τ η p l q (Φ.waves g₀) true
  have hb' := ref_nonneg K τ η p l q (Φ.waves g₀) false
  have hr'₁ := ref_excess_nonneg W R p₁ l₁ q (Φ.waves g₀)
  have hpay := pay (numbered Φ) hv hsign hf hload hq hd hL hw hr hr' hs hc₀ hc₁ hz
    ha hc hb hC hB hE hF hG h₂ hπ hO hn hstrip hlab hprice hH he hb'
    (add_nonneg hr'₁ (by positivity)) hpr
  let X := surfaceCubes .d2 q O
  let E₀ i := Planar.measured p l K τ η (Ψ.waves g₀) (enlarged .d2 L q i) true
  let d₀ := Planar.gamma p p₁ l l₁ q W K τ η C₂ (Ψ.waves g₀)
  have he₀ : labelEmpty p l q K τ η f = E₀ :=
    funext fun i => measured_resolution K p l τ η g₀ Ψ (enlarged .d2 L q i) true
  rw [he₀] at hpay
  refine replace_prices X (div_pos (by positivity) hr0) hw0 hcw he hfee E₀
    (gamma p p₁ l l₁ q W K τ η C₂ f) d₀ ?_ hpay
  intro i hi
  have hcap := capped hTest hδ hr1 hr' h4q hL h4 hd (Finset.mem_filter.mp hi).1 h₂ p l K τ η hf
  change min _ _ ≤ min (Planar.gamma p p₁ l l₁ q W K τ η C₂ ((numbered Ψ).waves g₀) i) _ + _ at hcap
  rw [gamma_resolution] at hcap
  exact hcap

end PlanarCost

end ExactHubbard.Coherent
