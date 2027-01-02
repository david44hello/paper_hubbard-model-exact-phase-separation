-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideTotals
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
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

/-- Translation averages tested at the individual corners. -/
structure ReferencePrices (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (τ η u v r : ℝ) (g : V .d2 L → Family (Fin n) L) : Prop where
  empty : ∀ i ∈ corners .d2 L q, (Outside.unifSiteLaw .d2 L).mean
    (fun t => labelEmpty p l q K τ η (g t) i) ≤ 9*((q:ℝ)/R)^2*u
  bad : ∀ i ∈ corners .d2 L q, (Outside.unifSiteLaw .d2 L).mean
    (fun t => labelBad p l q K τ η (g t) i) ≤ 9*((q:ℝ)/R)^2*v
  excess : ∀ i ∈ corners .d2 L q, (Outside.unifSiteLaw .d2 L).mean
    (fun t => familyExcess p₁ l₁ q W R (g t) i/((q:ℝ)/R)^2) ≤ r

variable {C₁ Cw H u v r : ℝ}

set_option maxHeartbeats 2200000 in
theorem pay {j : ℕ} {a' : V .d2 L → Occupation .d2 L → ℝ}
    {g₀ : TJConf (V .d2 L) → ℝ} (Φ : Recorded .d2 L j)
    (hv : IsLocalGauge (torusGraph 2 L) g₀) (hsign : ∀ t, Spin.shiftSigns (d := .d2) t (a' t))
    (hf : nsq f = 1)
    (hload : Reference.load R Finset.univ g₀ Φ ≤ B*vol .d2 R (Finset.univ : Region .d2 L))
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
    let g := fun t => projectedFamily (movedRecord Φ (hsign t)) g₀
    0 ≤ u → 0 ≤ v → 0 ≤ r → ReferencePrices p p₁ l l₁ q W K τ η u v r g →
    let s := (q:ℝ)/R
    let X := surfaceCubes .d2 q O
    let γ := gamma p p₁ l l₁ q W K τ η C₂ f
    drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b f g + H*area q R O ≤
      (C₁/w+C₁*u+Cw*v+
        Cw*r)*s*(X.card:ℝ) +
      C₁/s * (∑ i ∈ X, labelEmpty p l q K τ η f i) +
      Cw/s * (∑ i ∈ X, min (γ i) (s^2)) := by
  intro g hu hu' hd' href s X γ
  have hw0 : 0 < w := by linarith
  have hr0 : 0 < R := by linarith
  have hs0 : 0 < s := by unfold s; linarith only [hw,hs]
  have hv' := labelEmpty_nonneg p l q K τ η f
  have hγ (i) : 0 ≤ γ i := add_nonneg (add_nonneg (labelBad_nonneg ..)
    (le_max_left _ _)) (familyExcess_nonneg ..)
  obtain ⟨S,hS,he⟩ := hO
  have hy : EitherSurface R w q O := ⟨S,hS,Or.inl he⟩
  let Y := Geometry.outerSet (gap R w) O
  have hy' : EitherSurface R w q Y := ⟨S,hS,Or.inr (congrArg (Geometry.outerSet (gap R w)) he)⟩
  have hn₁ (x : Placement L q p l) : (snap O x).Nonempty := by
    have heq : left O (x,x.2) = snap O x := snapped_eq ..
    rw [← heq]
    exact (hn (x,x.2)).1
  have hn₂ (x : Placement L q p l) : (snap Y x).Nonempty := by
    have heq : right (gap R w) O (x,x.2) = snap Y x := snapped_eq ..
    rw [← heq]
    exact (hn (x,x.2)).2
  have hgt (t) : nsq (g t) = 1 :=
    projected_unit (d := .d2) (g := g₀) (L := L) hv.sq_one _
  have hz' : 0 < ζ := hz.symm ▸ div_pos hc₀ hw0
  have hzw : ζ ≤ 1/w := hz.symm ▸ div_le_div_of_nonneg_right hc₁ hw0.le
  rw [split_charges]
  have heA : area q R O = (X.card:ℝ)*s := by unfold area; rw [show Dim.d2.toNat-1=1 by rfl,pow_one]
  rw [heA]
  refine sum_costs X _ _ _ _ hs0 hw0 hu hu' hd' hv' hγ hprice hH ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    exact first_mean hq hL hw hr hr' hs hc₀ hc₁ hz ha hc hb hC hE h₂ hf hπ (hv' i)
      (hstrip O hy i hi' f hf) (hlab O hy hn₁ i hi' f hf)
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).1
    have hm := mean_strip hv hsign hload hq hd hw0 hr0 hz' hzw hC hB
      (fun t => hstrip Y hy' i hi' _ (hgt t))
    have hm' := hm.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (href.excess i hi') (div_nonneg hC hz'.le))) hs0.le)
    exact cold_mean hq hs0 hc hb hF hG hE (fun t => hlab Y hy' hn₂ i hi' (g t) (hgt t)) r hm'
      (href.bad i hi') (href.empty i hi')

end PlanarCost

end ExactHubbard.Coherent
