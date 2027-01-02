-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SuppliedPayment
public import ExactHubbard.PlanarComparison
public import ExactHubbard.EndRegions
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

variable {a₀ m₀ C₀ U ε pL ξ σ : ℝ}

set_option maxHeartbeats 3300000 in
theorem two_regions {Z : Interaction .d2} {g₀ : TJConf (V .d2 L) → ℝ}
    {a' : V .d2 L → Occupation .d2 L → ℝ}
    (hA : AllowedAt Z L U C₀ (kappaConst .d2 + 1) ε m₀)
    (hmin : Lowest Z U a₀ m₀ L pL) (hU : 300000 ≤ U)
    (hZ : |a₀ - exchangeDensity 2| ≤ ε) (hrU : R = polaronR .d2 U)
    (ht : IsEvenTorusSize L)
    (hv : IsLocalGauge (torusGraph 2 L) g₀) (hsign : ∀ t, Spin.shiftSigns (d := .d2) t (a' t))
    (hsl : |reducedSlope .d2 U m₀ C₀ - kappaConst .d2| ≤ σ)
    (hsea : seaBulkDefect .d2 L R (reducedSlope .d2 U m₀ C₀)+2*ε+pL ≤ shellLimit .d2 w)
    (hp : CellParams L p l) (hl : 2*l ≤ L) (hp₁ : CellParams L p₁ l₁) (hl₁ : 2*l₁ ≤ L)
    (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hδ : 0 ≤ δ) (hcw : 0 ≤ Cw)
    (hfee : Cw*δ*(75*B + excessFactor C₂) ≤ 1/w)
    (hTest : Tests L p₁ l₁ q W R δ)
    (hq : 2 ≤ q) (hd : q ∣ L) (hL : 5*q ≤ L) (hw : 24 ≤ w)
    (hr : 2 ≤ R) (hr' : CrudeApply.occR .d2 ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hsmall : (l:ℝ) ≤ R) (hwall : 2 * walls .d2 C₀ * w ≤ R)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (hz : ζ = c₀/w)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hG : 0 ≤ G) (h₂ : 0 ≤ C₂)


    (hav : AtSum L l q kc hq C₀ R w ς ζ θ a c b σ)
    (hstrip : ∀ Y : Region .d2 L, EitherSurface R w q Y →
       ∀ Q ∈ corners .d2 L q, ∀ {j' : ℕ} (f : Family (Fin j') L), nsq f = 1 → StripPrice hq p p₁ l l₁ kc W ς ζ R C Y Q f)
    (hlab : ∀ Y : Region .d2 L, EitherSurface R w q Y → (∀ x : Placement L q p l, (snap Y x).Nonempty) →
       ∀ Q ∈ corners .d2 L q, ∀ {j' : ℕ} (f : Family (Fin j') L), nsq f = 1 → LabelPrice hq p l K τ η θ E F G Y Q f)

    (hprice : Rates C₁ Cw a c b B C C₂ w c₀ ζ E F G)
    (S : Region .d2 L) (hS : S ⊆ corners .d2 L q) (hO : O = S.biUnion (cube q))
    (hπ : SurfaceLaw .d2 R w 10 q O (Exterior.law hq p l O))
    (v : V .d2 L → ℝ) (hv' : ∀ x, v x ∈ Set.Icc (0:ℝ) (U/4))
    {X Y : Ensemble .d2 L} {Ψ : Recorded .d2 L n} {Φ : Recorded .d2 L j}
    (hX : X.RecordedBy Ψ) (hY : Y.RecordedBy Φ)
    (hξ : ξ ∈ Set.Icc (0:ℝ) 1) (hy : Y.energy Z U a₀ m₀ Finset.univ 0 ≤ (-pL+ξ)*volume .d2 U L)
    (hload : Reference.load R Finset.univ g₀ (numbered Φ) ≤ B*vol .d2 R (Finset.univ : Region .d2 L)) :
    let π := Exterior.law hq p l O;
    -pL * π.mean (vol .d2 R) - ξ * volume .d2 U L -
      price p p₁ l l₁ q W K O τ η C₁ Cw C₂ g₀ Ψ Φ ≤
      π.mean (denseRhs X Z U a₀ m₀ ε (272*Dim.d2.toNat) v) := by
  intro π
  by_cases he : O = ∅ ∨ O = Finset.univ
  · obtain ⟨he',h⟩ := endpoint_join hA hp hl hq he hmin hξ.1 v hv' X (272*Dim.d2.toNat)
    simpa [price,π,he',hrU] using h
  have ho : O.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => he (Or.inl h)
  have ho' : Oᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h =>
    he (Or.inr (by simpa using congrArg (fun Y : Region .d2 L => Yᶜ) h))
  subst O
  have hw0 : 0 < w := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  obtain ⟨hg1,hg2,hg3,hg4,_⟩ := gap_bounds hr1 (by linarith : 4 ≤ w) hsmall hs
  have hn := both_nonempty hp hd hg1 hg2 hS ho ho'
  have hM : 0 ≤ shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  have hjoin := hav K hk hoff p hp (by omega) hr1 hsmall (Nat.le_ceil _)
    hg3 hg4 S hS hn hA hmin hU g₀ hv hZ hrU v hv' hsl hM hξ hsea hX hY hsign hy
  have hfr : 1/w ≤ fringe/w := by
    apply div_le_div_of_nonneg_right _ hw0.le
    unfold fringe
    linarith only [shellCoeff_pos .d2]
  have hpay := supplied_pay Ψ Φ ht hv hsign hp hl hp₁ hl₁ hk hoff hδ hcw hfee hTest
    hload hq hd hL hw hr hr' hs hc₀ hc₁ hz ha hc hb hC hB hE hF hG h₂ hπ ⟨S,hS,rfl⟩
    hn hstrip hlab hprice hfr
  rw [sub_le_iff_le_add]
  rw [add_assoc] at hjoin
  exact hjoin.trans (add_le_add le_rfl ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (wall_fee .d2 hw0 hr0 hwall)
      (area_nonneg q hr0 _))).trans hpay))

end PlanarCost

end ExactHubbard.Coherent
