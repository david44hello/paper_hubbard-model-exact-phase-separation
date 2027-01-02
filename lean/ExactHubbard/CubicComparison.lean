-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReferenceRegime
public import ExactHubbard.CubicTest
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

open FixedU.Marginal FixedU.Marginal.Reference FixedU.Marginal.RefCells
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
open Join GluePrice
variable {C C₀ b w ς ζ τ η η' C₂ U ε x : ℝ} {L q m l : ℕ} [NeZero L]
    {Z : Interaction .d3}

set_option maxHeartbeats 3600000 in
theorem cubic_comparison (hc : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b w ς ζ : ℝ}, b ∈ Set.Ioc (0:ℝ) (1/16) → 24 ≤ w →
    0 < ς → ς < 1 → pathConst .d3 * ς ≤ 1/2 →
    ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4 →
    0 < ζ → ζ*w ≤ 1/100 →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {C₂ η : ℝ}, 0 ≤ C₂ → 0 < η → η ≤ η₀ →
    ∃ S₀ ε₀ τ₀ : ℝ, 1000*w ≤ S₀ ∧ 0 < ε₀ ∧ 0 < τ₀ ∧
    ∀ {τ : ℝ} (hτ : 0 < τ), τ ≤ τ₀ → ∀ᶠ U : ℝ in atTop,
    ∀ ε ∈ Set.Icc (0:ℝ) ε₀, ∀ (Z : Interaction .d3), Z.Bounds U C₀ ε →
    ∀ H : Contacts Z U b,
    let R := polaronR .d3 U
    let l := Exterior.side R
    ∀ (q : ℕ) (hq : 2 ≤ q), S₀ ≤ (q:ℝ)/R → CorrectPeriod R (ς*ζ) q →
    w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R →
    Exterior.Geometry R w q l (Exterior.readings R) →
    ∀ x : ℝ, 0 < x → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    PhysicalComparison H C C₀ C₂ ε w ς ζ η x hτ hq L := by
  obtain ⟨C,hC,hstate⟩ := high_states .d3 hc
  obtain ⟨e₀,he₀,hbad⟩ := family_bad_eventually (α := HubbardTexture.alpha0)
    (by norm_num [thetaVal,HubbardTexture.alpha0]) (by norm_num [HubbardTexture.alpha0])
    Flex.fixed_at_ratio
  refine ⟨C,hC,?_⟩
  intro b w ς ζ hb hw hs hs' hpath hshell hz hzw
  have hw' : 0 < w := by linarith
  have hb' := hb.1
  have hρ := Sec1.rhoStarConst_pos .d3
  obtain ⟨e₁,s₁,he₁,hs₁,hbud⟩ := cubic_budget C₀ hb' hw hs hs' hpath hshell hz hzw hC.le
  obtain ⟨e₂,s₂,R₀,he₂,hs₂,_,hdraw⟩ := FullCharge.draw_thresholds .d3 hw hs hs' hz hzw
  let t := min (min e₁ e₂) (rhoStarConst .d3/4)
  have ht : 0 < t := lt_min (lt_min he₁ he₂) (by positivity)
  have htρ : 2*t < rhoStarConst .d3 := by
    linarith only [show t ≤ rhoStarConst .d3 / 4 from min_le_right _ _,hρ]
  refine ⟨min e₀ (min (cellsEta0 .d3 w t / 2) (b * rhoStarConst .d3 / 2)),
    lt_min he₀ (lt_min (half_pos (cellsEta0_pos .d3 hw'.le ht)) (by positivity)),?_⟩
  intro C₂ η h₂ hη he
  obtain ⟨he',hsmall,hbη⟩ := (show η ≤ e₀ ∧ η ≤ cellsEta0 .d3 w t/2 ∧ η ≤ b*rhoStarConst .d3/2 by
    simpa only [le_min_iff] using he)
  obtain ⟨S₀,hS₀,hsb⟩ := hbad hb' (by linarith only [hb.2]) (by linarith : 8 ≤ w) hη he'
  have htol := RefCells.tolerance_pos .d3 hw' hb' hη ς ζ
  obtain ⟨δ,τ₀,hδ,_,hτ₀,hdef⟩ := hsb _ htol
  have hM : 0 < shellLimit .d3 w := by
    have := shellCoeff_pos .d3
    unfold shellLimit
    positivity
  obtain ⟨ε₀,hε₀,hst⟩ := hstate hb (lt_min hs₁ hs₂) hδ hM
  refine ⟨S₀,ε₀,τ₀,hS₀,hε₀,hτ₀,?_⟩
  intro τ hτ hτ'
  have hbud' := hbud ht ((min_le_left _ _).trans (min_le_left _ _)) htρ hη
    (by linarith only [hsmall]) hbη h₂ hτ
  have hR := Layout.radii .d3
  filter_upwards [hst,hR.eventually hbud',hR.eventually (hdef τ hτ hτ'),
    hR.eventually_ge_atTop R₀,hR.eventually_ge_atTop (2*walls .d3 C₀*w)]
    with U hsU hbU hdU hrU hbig
  intro ε hε Z hZ H R l q hq hq' hper hl hu hgeo x hx
  have hU := hsU.1
  have hr : 0 < R := polaronR_pos .d3 hU
  obtain ⟨ξ,hξ,hchoice⟩ := hsU.2 ε hε Z hZ H _ (half_pos hx)
  have heq : R = polaronR .d3 (4/exchangeJ U) := by
    simp only [R,exchangeJ,div_div_eq_mul_div]; congr 1; ring
  let _ : NeZero (Exterior.readings R) := ⟨by have := hgeo.read; omega⟩
  filter_upwards [hchoice,hdU (by unfold exchangeJ; positivity) heq q hq' hgeo,
      eventually_ge_atTop (3*q)] with L htL hdL h3
  intro inst htL' hd
  obtain ⟨V⟩ := htL htL'
  have D := hdraw (L := L) hrU (show t ≤ e₂ from (min_le_left _ _).trans (min_le_right _ _))
    V.nonneg (V.slope.trans (min_le_right _ _)) (by omega) hd (hS₀.trans hq') hl hu hper
  unfold PhysicalComparison
  intro R' l' g u hg hsg v hv m n hp K G hk hoff S hS O π hcell ho ho' f ψ hψ
  have hB := surface_fraction htL' hU V.recorded hg hsg G K h3 hk hoff hτ hcell htol.le
    V.upper (V.energy hg) (by
      intro mesh ι instι y hy hy₀ hy₁
      have H' := hdL htL' G K hoff y hy
      dsimp only at H'
      rw [GlueAverage.vol_univ] at H'
      exact H' hy₀ hy₁) O
  have H' := hbU V.allowed V.lowest htL' V.large V.bulk rfl hg hsg v hv
    (V.slope.trans (min_le_left _ _)) D hq hp K K G hk hoff hper S hS ho ho' hψ V.recorded
    hM.le V.ξsmall V.sea V.physical (V.load hg) _ V.lower
    (translated_density htL' hU V.recorded hg hsg) hB
  have ha : 0 ≤ π.mean (vol .d3 R) :=
    Finset.sum_nonneg fun I _ => mul_nonneg (π.nonnegative _) (by unfold vol; positivity)
  have hvol : π.mean (vol .d3 R) ≤ volume .d3 U L := by
    exact (π.mean_le fun I _ => GlueAverage.vol_mono hr I).trans_eq
      ((π.mean_const _).trans (GlueAverage.vol_univ .d3 L R))
  have he := adjust_comparison ha hvol (wall_fee .d3 hw' hr hbig) (area_nonneg q hr O)
    hξ.1.le hξ.2 V.approx H'
  dsimp only [interfaceCost,R',R,l',l,O,π,hcell] at he ⊢
  linarith only [he]

end ExactHubbard.Coherent
