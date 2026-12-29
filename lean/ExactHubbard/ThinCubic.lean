-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinRates
public import ExactHubbard.Dense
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

open FixedU.Marginal FixedU.Marginal.Reference FixedU.Marginal.RefCells
open Crude Whitney WeakExchange.Geometry CrudeApply GlueAverage CellSurface FullCharge MeasureTheory
open Join GluePrice Restore

/-- The dyadic alignment is on the torus side alone. -/
def Aligned3D (b C₀ : ℝ) : Prop :=
  ∃ C₂₀ : ℝ, 1 ≤ C₂₀ ∧ ∀ C₂ ≥ C₂₀, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ w ≥ C₁,
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ Cw ρ : ℝ, 1000*w ≤ Cw ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
    ∀ (τ : ℝ) (hτ : 0 < τ), ∀ S : ℝ, Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop,
    let R := polaronR .d3 U
    ∀ αZ ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction .d3, Z.Bounds U C₀ αZ →
    ∀ H : Contacts Z U b,
    let l := Exterior.side R
    ∀ (q : ℕ) (hq : 2 ≤ q), (q:ℝ)/R ∈ Set.Icc Cw S →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → CorrectPeriod R ρ L →
    ∀ K : Cells .d3 L R w, K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p] (hp : CellParams L p l) (hl : 2*l ≤ L),
    ∀ O : Region .d3 L, (∃ T ⊆ corners .d3 L q, O = T.biUnion (cube q)) →
    let π := Exterior.law hq p l O
    SurfaceLaw .d3 R w 10 q O π →
    ∀ (pL ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    ∀ g : TJConf (V .d3 L) → ℝ, IsLocalGauge (torusGraph 3 L) g →
    ∀ u : V .d3 L → Occupation .d3 L → ℝ, (∀ t, Spin.shiftSigns (d := .d3) t (u t)) →
    Lowest Z U H.a₀ H.m L pL →
    ∀ κ : V .d3 L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ F : Cubic.Selection L p l, Cubic.Covers F q O →
    ∀ f g₀ : Ensemble .d3 L,
    g₀.energy Z U H.a₀ H.m Finset.univ 0 ≤ (-pL + ε) * volume .d3 U L →
    ∃ (n n' : ℕ) (ψ : Recorded .d3 L n) (φ : Recorded .d3 L n'),
      f.RecordedBy ψ ∧ g₀.RecordedBy φ ∧
    let s := (q:ℝ)/R
    let QO := surfaceCubes .d3 q O
    let vectors := ψ.waves g
    let v := fun Q => Cubic.readMeanC hp hl hq O F K hτ η vectors (enlarged .d3 L q Q)
    let γ := fun Q => v Q false + max 0 (R^2 * (∑ i, kinetic .d3 (enlarged .d3 L q Q) (vectors i)) - C₂*s^3)
    let ν := Cubic.meanRef hp hl hq O K hτ η g u φ;
    (-pL) * π.mean (vol .d3 R) - ε * vol .d3 R (Finset.univ : Region .d3 L) -
      (C₁/w + C₁*ν true + Cw*ν false) * s^2 * QO.card -
      C₁/s * (∑ Q ∈ QO, v Q true) - Cw/s * (∑ Q ∈ QO, min (γ Q) (s^3)) ≤
      π.mean (denseRhs f Z U H.a₀ H.m αZ C₁ κ)

set_option maxHeartbeats 4200000 in
theorem torus_cubic {C₀ b : ℝ} (hc : 0 < C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16)) :
    Aligned3D b C₀ := by
  obtain ⟨C,ς,hC,hs,hs',h⟩ := supplied_regions hc
  refine ⟨1,le_rfl,?_⟩
  intro C₂ h₂
  let C₁ := max 816 (max (flatRate C C₀ C₂ ς) (max (emptyRate .d3 24)
    (Cube.coldRate .d3 * Cube.emptyRate .d3)))
  have h₁ : 816 ≤ C₁ ∧ flatRate C C₀ C₂ ς ≤ C₁ ∧ emptyRate .d3 24 ≤ C₁ ∧
      Cube.coldRate .d3 * Cube.emptyRate .d3 ≤ C₁ := by
    simp only [← max_le_iff]; exact le_rfl
  refine ⟨C₁,by linarith only [h₁.1],?_⟩
  intro w hw
  have hw24 : 24 ≤ w := by linarith only [hw,h₁.1]
  have hw0 : 0 < w := by linarith only [hw24]
  let ζ := (1/100)/w
  obtain ⟨η₀,he,h'⟩ := h b hb C₂ (by linarith only [h₂]) w hw24
  refine ⟨η₀,he,?_⟩
  intro η hη hη'
  let Cw := max (1000*w) (max (varyingRate C₀ w ς ζ η) (fullBadRate .d3 w η ς ζ 24))
  have hcw : 1000*w ≤ Cw ∧ varyingRate C₀ w ς ζ η ≤ Cw ∧
      fullBadRate .d3 w η ς ζ 24 ≤ Cw := by
    simp only [← max_le_iff]; exact le_rfl
  have hρ : ς*ζ ≤ 1/2 := by
    have hz : 0 < ζ := by unfold ζ; positivity
    apply (mul_le_of_le_one_left hz.le hs'.le).trans
    exact (div_le_iff₀ hw0).mpr (by linarith only [hw24])
  refine ⟨Cw,ς*ζ,hcw.1,by unfold ζ; positivity,hρ,?_⟩
  intro τ hτ S _
  obtain ⟨ε₀,hε,h''⟩ := h' η ⟨hη,hη'⟩ τ hτ
  refine ⟨ε₀,hε,?_⟩
  filter_upwards [h'',eventually_gt_atTop (0:ℝ)] with U hU hu
  intro R ε he Z hZ H l q hq hr
  have hgrid := hU ε he Z hZ H q hq (hcw.1.trans hr.1)
  filter_upwards [hgrid,eventually_ge_atTop (3*q)] with L hL hL'
  intro inst ht hd hper K hk hK p instp hp hl O hO π _ pL ξ hξ hξ' g hg u hu' hmin v hv F hF f f' hf'
  obtain ⟨k,j,ψ,φ,hψ,hφ,hi⟩ :=
    hL ht hd hper K hp hl O hO F hF hg hu' v hv pL ξ hmin ⟨hξ,hξ'⟩ f f' hf'
  refine ⟨k,j,ψ,φ,hψ,hφ,?_⟩
  have hbnd := cubic_rates hp hl hq K O hτ η g hu' F ht hg hd hL' hk hK
    (polaronR_pos .d3 hu) hw0 h₁.2.1 h₁.2.2.1 h₁.2.2.2 hcw.2.1 hcw.2.2 ψ φ
  have hcoef : 272*(Dim.d3.toNat : ℝ) ≤ C₁ := by
    exact le_trans (by norm_num [Dim.toNat] : 272*(Dim.d3.toNat : ℝ) ≤ 816) h₁.1
  have hvol : vol .d3 R (Finset.univ : Region .d3 L) = volume .d3 U L := by
    rw [GlueAverage.vol_univ]; rfl
  dsimp only
  rw [hvol,← sub_add_eq_sub_sub,← sub_add_eq_sub_sub,← add_assoc]
  exact (sub_le_sub_left hbnd _).trans (hi.trans (dense_monotone hcoef _ _ _ _ _ _ _ _))

/-- The initial target puts its divisibility condition on the smaller side. -/
theorem dense_cubic {C₀ b : ℝ} (hc : 0 < C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16)) :
    Dense3D b C₀ := by
  obtain ⟨c,hc',h⟩ := torus_cubic hc hb
  refine ⟨c,hc',?_⟩
  intro C₂ h₂
  obtain ⟨C₁,h₁,h'⟩ := h C₂ h₂
  refine ⟨C₁,h₁,?_⟩
  intro w hw
  obtain ⟨η₀,hη₀,h''⟩ := h' w hw
  refine ⟨η₀,hη₀,?_⟩
  intro η hη hη'
  obtain ⟨Cw,ρ,hcw,hρ,hρ',h'''⟩ := h'' η hη hη'
  refine ⟨Cw,ρ,hcw,hρ,hρ',?_⟩
  intro τ hτ S hS
  obtain ⟨ε₀,hε₀,hb'⟩ := h''' τ hτ S hS
  refine ⟨ε₀,hε₀,?_⟩
  filter_upwards [hb'] with U hU
  intro R ε he Z hZ H l q hq hper hr
  filter_upwards [hU ε he Z hZ H q hq hr] with L hL
  intro inst ht hd
  obtain ⟨k,hk,hk',hd'⟩ := hper
  exact hL ht hd ⟨k,hk,hk',hd'.trans hd⟩

end ExactHubbard.Coherent.Thin
