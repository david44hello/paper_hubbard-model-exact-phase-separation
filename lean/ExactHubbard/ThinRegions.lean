-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SuppliedRegions
public import ExactHubbard.ThinPhysical
public import ExactHubbard.ThinScales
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

set_option maxHeartbeats 3200000 in
/-- Dense-region comparison on the cubic lattice for every first reading covering the surface.
The first ensemble is arbitrary. The reference must satisfy the stated grand-energy
bound. The translated reference fractions are means over the actual surface cubes. -/
theorem supplied_regions (hc : 0 < C₀) :
    ∃ C ς : ℝ, 0 < C ∧ 0 < ς ∧ ς < 1 ∧
    ∀ b ∈ Set.Ioc (0:ℝ) (1/16), ∀ C₂ : ℝ, 0 ≤ C₂ → ∀ w : ℝ, 24 ≤ w →
    let ζ := (1/100)/w
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∀ τ : ℝ, ∀ hτ : 0 < τ,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ (Z : Interaction .d3), Z.Bounds U C₀ ε →
    ∀ H : Contacts Z U b, ∀ (q : ℕ) (hq : 2 ≤ q), 1000*w ≤ (q:ℝ)/polaronR .d3 U →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    CorrectPeriod (polaronR .d3 U) (ς*ζ) L →
      let R := polaronR .d3 U
      let l := Exterior.side R
      ∀ K : Cells .d3 L R w, ∀ {m : ℕ} [NeZero m] (hp : CellParams L m l) (hl : 2*l ≤ L),
      ∀ O : Region .d3 L, UnionGrid (d := .d3) q O →
      let π := Exterior.law hq m l O
      ∀ F : Cubic.Selection L m l, Cubic.Covers F q O →
      ∀ {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ},
      IsLocalGauge (torusGraph 3 L) g →
      ∀ hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t),
      ∀ v : V .d3 L → ℝ, (∀ x, v x ∈ Set.Icc (0:ℝ) (U/4)) →
      ∀ p ξ : ℝ, Lowest Z U H.a₀ H.m L p → ξ ∈ Set.Icc (0:ℝ) 1 →
      ∀ f f' : Ensemble .d3 L,
      f'.energy Z U H.a₀ H.m Finset.univ 0 ≤ (-p+ξ)*volume .d3 U L →
      ∃ (k j : ℕ) (ψ : Recorded .d3 L k) (φ : Recorded .d3 L j),
        f.RecordedBy ψ ∧ f'.RecordedBy φ ∧
        -p * π.mean (vol .d3 R) - ξ * volume .d3 U L -
          physicalCost hp hl hq K O hτ η g hu F C C₀ C₂ ς ζ ψ φ ≤
          π.mean (denseRhs f Z U H.a₀ H.m ε (272*Dim.d3.toNat) v) := by
  obtain ⟨C,ς,hC,hς,hς',h⟩ := supplied_scales hc
  refine ⟨C,ς,hC,hς,hς',?_⟩
  intro b hb C₂ h₂ w hw ζ
  obtain ⟨η₀,he,h'⟩ := h b hb C₂ h₂ w hw
  refine ⟨η₀,he,?_⟩
  intro η hη τ hτ
  obtain ⟨ε₀,hε,hsc⟩ := h' η hη τ hτ
  obtain ⟨e,he',hrg⟩ := Leaf.regime .d3 hc hb one_pos
  refine ⟨min ε₀ e,lt_min hε he',?_⟩
  filter_upwards [hrg,hsc] with U hr hU
  intro ε hε' Z hZ H q hq hs
  have hB := hr ε ⟨hε'.1,hε'.2.trans (min_le_right _ _)⟩ Z hZ H
  filter_upwards [hZ.2.2,hU ε ⟨hε'.1,hε'.2.trans (min_le_left _ _)⟩ Z hZ H q hq hs]
    with L hz hL
  intro inst ht hdiv hd R l K m instm hp hl O hO π F hF g u hg hu v hv p ξ hmin hξ f f' hf'
  by_cases hEnd : O = ∅ ∨ O = Finset.univ
  · obtain ⟨k,ψ,hψ⟩ := Leaf.recorded_exists f
    obtain ⟨j,φ,hφ⟩ := Leaf.recorded_exists f'
    have hA : AllowedAt Z L U C₀ (kappaConst .d3+1) ε H.m :=
      ⟨hz ht,hB.large,hB.cost,hB.radius,hc,hB.small,
        ⟨hB.left.trans (Contacts.ordered (H := H) hb),hB.right⟩,by have := ht.1; omega⟩
    obtain ⟨he0,he1⟩ := endpoint_join hA hp hl hq hEnd hmin hξ.1 v hv f (272*Dim.d3.toNat)
    refine ⟨k,j,ψ,φ,hψ,hφ,?_⟩
    simpa [physicalCost,firstPrice,secondPrice,GlueAverage.area,he0,π,R] using he1
  obtain ⟨S,hS,heO⟩ := hO
  have hne : O.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => hEnd (Or.inl he)
  have hne' : Oᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    hEnd (Or.inr (by simpa using congrArg (fun Y : Region .d3 L => Yᶜ) he))
  subst O
  obtain ⟨k,j,ψ,φ,hψ,hφ,hi⟩ :=
    hL ht hdiv hd K hp S hS (picked F) (picked_covers F _ hF) hne hne' hg hu v hv p ξ hmin hξ f f' hf'
  exact ⟨k,j,ψ,φ,hψ,hφ,by rw [physicalCost_eq]; exact hi⟩

end ExactHubbard.Coherent.Thin
