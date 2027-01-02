-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SuppliedScales
public import ExactHubbard.ThinCost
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
variable {C C₀ b w ς ζ τ η η' C₂ U ε : ℝ}

set_option maxHeartbeats 3600000 in
/-- The reference must be a near-minimizer. Its allowed error may be zero.
Both states may be mixed. No density is specified for the reference.
A selected reading is made on the first side and the translated fractions
on the other side are averaged over the actual boundary cubes. -/
theorem supplied_scales (hc : 0 < C₀) :
    ∃ C ς : ℝ, 0 < C ∧ 0 < ς ∧ ς < 1 ∧
    ∀ b ∈ Set.Ioc (0:ℝ) (1/16), ∀ C₂ : ℝ, 0 ≤ C₂ → ∀ w : ℝ, 24 ≤ w →
    let ζ := (1/100)/w
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∀ τ : ℝ, ∀ hτ : 0 < τ,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ (Z : Interaction .d3), Z.Bounds U C₀ ε →
    ∀ H : Contacts Z U b, ∀ (q : ℕ) (hq : 2 ≤ q), 1000*w ≤ (q:ℝ)/polaronR .d3 U →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    CorrectPeriod (polaronR .d3 U) (ς*ζ) L →
      SuppliedAt H C C₀ C₂ ε w ς ζ η hτ hq L := by
  obtain ⟨C,hC,hload⟩ := physical_load .d3 C₀
  obtain ⟨ς,hs,hs',hpath,hshell⟩ := Layout.mesh_aperture
  obtain ⟨C',_,hhigh⟩ := high_states .d3 hc
  refine ⟨C,ς,hC,hs,hs',?_⟩
  intro b hb C₂ h₂ w hw ζ
  have hw0 : 0 < w := by linarith
  have hz : 0 < ζ := by unfold ζ; positivity
  have hzw : ζ*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  obtain ⟨e₁,s₁,he₁,hs₁,hbud⟩ := supplied_budget C₀ hw hs hs' hpath hshell hz hzw hC.le
  obtain ⟨e₂,s₂,R₀,he₂,hs₂,_,hdraw⟩ := FullCharge.torus_draw_thresholds .d3 hw hs hs' hz hzw
  let t := min (min e₁ e₂) (rhoStarConst .d3/4)
  have hρ := Sec1.rhoStarConst_pos .d3
  have ht : 0 < t := lt_min (lt_min he₁ he₂) (by positivity)
  have htρ : 2*t < rhoStarConst .d3 := by
    linarith only [show t ≤ rhoStarConst .d3 / 4 from min_le_right _ _,hρ]
  refine ⟨cellsEta0 .d3 w t / 2, half_pos (cellsEta0_pos .d3 hw0.le ht),?_⟩
  intro η hη τ hτ
  have hbud' := hbud ht ((min_le_left _ _).trans (min_le_left _ _)) htρ hη.1
    (by linarith only [hη.2]) h₂ hτ
  have hM : 0 < shellLimit .d3 w := by
    have := shellCoeff_pos .d3
    unfold shellLimit
    positivity
  obtain ⟨e,he,hst⟩ := hhigh hb (lt_min hs₁ hs₂) one_pos hM
  obtain ⟨e',he',hrg⟩ := Leaf.regime .d3 hc hb one_pos
  refine ⟨min e e',lt_min he he',?_⟩
  have hR := Layout.radii .d3
  filter_upwards [hst,hrg,hload,hR.eventually hbud',hR.eventually (Layout.mesh_lengths hw),
      hR.eventually_ge_atTop R₀,hR.eventually_ge_atTop (2*walls .d3 C₀*w)]
    with U hstU hrgU hloadU hbU hlen hrU hbig
  intro ε hε Z hZ H q hq hq'
  have hU := hstU.1
  have hr : 0 < polaronR .d3 U := polaronR_pos .d3 hU
  have hpos := (hrgU ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ Z hZ H).pressure.1
  obtain ⟨ξ,hξ,hchoice⟩ := hstU.2 ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ Z hZ H 1 one_pos
  filter_upwards [hchoice,eventually_ge_atTop (3*q),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (polaronR .d3 U))]
    with L htL h3 hLR
  intro inst ht hd hper
  obtain ⟨V⟩ := htL ht
  have D := hdraw (L := L) hrU (show t ≤ e₂ from (min_le_left _ _).trans (min_le_right _ _))
    V.nonneg (V.slope.trans (min_le_right _ _)) (by omega) hd hq' hlen.1 hlen.2 hper
  obtain ⟨G⟩ := grid_nonempty_of_dvd .d3 L q hd
  unfold SuppliedAt
  intro R l K m hp S hS O π T hT ho ho' g u hg hu v hv p δ hmin hδ f f' hf'
  obtain ⟨k,ψ,hψ⟩ := Leaf.recorded_exists f
  obtain ⟨j,φ,hφ⟩ := Leaf.recorded_exists f'
  refine ⟨k,j,ψ,φ,hψ,hφ,?_⟩
  have hp' : p = V.p := unique_pressure hU hmin V.lowest
  subst p
  have hp₀ : -1 ≤ V.p := by linarith only [hpos,(abs_le.mp V.approx).1,hξ.2]
  have load := hloadU V.allowed ht hLR V.bulk V.lowest hp₀ hδ.2 hφ hg hf'
  have hbound := hbU V.allowed V.lowest ht V.large V.bulk rfl hg hu v hv
    (V.slope.trans (min_le_left _ _)) D hq hp K K G hper S hS T hT ho ho' hψ hφ hM.le hδ
    V.sea hf' load
  have hfee := mul_le_mul_of_nonneg_right (wall_fee .d3 hw0 hr hbig) (area_nonneg q hr O)
  rw [sub_le_iff_le_add]
  unfold surfaceCost
  rw [← add_assoc]
  exact hbound.trans (add_le_add le_rfl hfee)

end ExactHubbard.Coherent.Thin
