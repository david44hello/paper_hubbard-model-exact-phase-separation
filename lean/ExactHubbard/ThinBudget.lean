-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SuppliedBudget
public import ExactHubbard.ThinSplit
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
open Join GluePrice

variable {C C₀ b w ς ζ τ η η' C₂ : ℝ}

set_option maxHeartbeats 2200000 in
/-- Keep the measured fractions of the supplied reference on the second
surface. No lower bound on the filling or upper bound on its bad fraction
is needed. The first state uses precisely the selected readings. -/
theorem supplied_budget (C₀ : ℝ) (hw : 24 ≤ w)
    (hs : 0 < ς) (hs' : ς < 1) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hzw : ζ*w ≤ 1/100) (hC : 0 ≤ C) :
    ∃ η₀ δ : ℝ, 0 < η₀ ∧ 0 < δ ∧
    ∀ {η' η C₂ τ : ℝ}, 0 < η' → η' ≤ η₀ → 2*η' < rhoStarConst .d3 →
    0 < η → 2*η ≤ cellsEta0 .d3 w η' → 0 ≤ C₂ →
    ∀ hτ : 0 < τ, ∀ᶠ R : ℝ in atTop,
    let l := Exterior.side R
    ∀ {L q m k j : ℕ} [NeZero L] {U p a₀ m₀ b₁ ε : ℝ} {Z : Interaction .d3},
      AllowedAt Z L U C₀ b₁ ε m₀ → Lowest Z U a₀ m₀ L p → IsEvenTorusSize L → 300000 ≤ U →
      |a₀ - exchangeDensity 3| ≤ ε → R = polaronR .d3 U →
    ∀ {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
      (hg : IsLocalGauge (torusGraph 3 L) g) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
      (v : V .d3 L → ℝ), (∀ x, v x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope .d3 U m₀ C₀
    |μ-kappaConst .d3| ≤ δ →
    ∀ (D : DrawScales .d3 L q l R w ς ζ η' μ (dyadicCutoff ς ζ R))
      (hq : 2 ≤ q) (hp : CellParams L m l) (K K' : Cells .d3 L R w) (_G : WeakExchange.Grid .d3 L q),
      CorrectPeriod R (ς*ζ) L →
    ∀ (S : Region .d3 L), S ⊆ corners .d3 L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq m l O
    let hv := validCellParams_iff_cellParams.mpr hp
    ∀ T : Selected.Choice .d3 L m l, OnSurface T q O →
    O.Nonempty → Oᶜ.Nonempty →
    ∀ {f f' : Ensemble .d3 L} {ψ : Recorded .d3 L k} {φ : Recorded .d3 L j},
    f.RecordedBy ψ → f'.RecordedBy φ →
    ∀ {M ξ : ℝ}, 0 ≤ M → ξ ∈ Set.Icc (0:ℝ) 1 → seaBulkDefect .d3 L R μ + 2*ε + p ≤ M →
    f'.energy Z U a₀ m₀ Finset.univ 0 ≤ (-p+ξ)*volume .d3 U L →
    load R Finset.univ g (numbered φ) ≤ C * vol .d3 R (Finset.univ : Region .d3 L) →
    let Y := amplitudes g (numbered ψ).ψ
    let F := ensemble g hu (numbered φ)
    let νe := surfaceMean q O (emptyFraction hv hτ q K' η F)
    let νb := surfaceMean q O (badFraction hv hτ q K' η F)
    let a := Cube.hotRate .d3 C₀
    let c := Cube.coldRate .d3
    let H := totalBadFactor .d3 w ς ζ 24;
    -p * ρ.mean (vol .d3 R) - ξ * volume .d3 U L ≤
      ρ.mean (denseRhs f Z U a₀ m₀ ε (272*Dim.d3.toNat) v) +
      (firstPrice q R w (Cube.areaRate a c ς C₂) (c*Cube.emptyRate .d3)
        (Cube.defectRate a c H ς w η) O (Selected.recordEmpty T hv hτ q K η Y)
        (fun z => Selected.recordBeta T hv hτ q K η Y z + Cube.surplus R C₂ q Y z) +
        stripRate ς C / w * area q R O +
        secondPrice q R w (totalAreaFactor .d3 24) (emptyRate .d3 24)
          (fullBadRate .d3 w η ς ζ 24) νe νb O) +
      (walls .d3 C₀ / R + M * shellCoeff .d3 * w) * area q R O := by
  obtain ⟨e,δ,R₀,he,hδ,hR₀,h⟩ := Thin.numbered_average .d3 hw hs hs' hz hzw
  refine ⟨e,δ,he,hδ,?_⟩
  intro η' η C₂ τ he' hle he'' hη hη' h₂ hτ
  have hw' : ζ < 1/w := (lt_div_iff₀ (by linarith : 0 < w)).mpr (by linarith only [hzw])
  filter_upwards [Thin.combined hτ hs hpath hshell hz
    (by linarith : 4 ≤ w) hw' h₂ he' he'' hη hη' hC (le_refl 1) C₀,
    eventually_ge_atTop R₀] with R href hR
  intro l L q m k j _ U p a₀ m₀ b₁ ε Z hA hl ht hU ha hr g u hg hu v hv' μ hμ D hq hp K K'
    G hper S hS O ρ hv T hT ho ho' f f' ψ φ hf hf' M ξ hM hξ hcap hφ hload Y F νe νb a c H
  have hi := h hR hle hA hl ht hU hg ha hr v hv' hμ D K K' hq hp S hS T hT ho ho'
    hf hf' hτ hu hM hξ hcap hφ
  have hn' := D.nonempty hp hS ho ho'
  have hprice := href hg hu (numbered ψ) (numbered φ) hq hp K K' G T D hS hper
    hload ho hn'
  have hF : ∀ t, nsq (F t) = 1 :=
    fun t => amplitudes_unit (d := .d3) (L := L) (g := g) hg.sq_one ((numbered φ).shift hu t)
  have hcells := mean_cubePrice_sum hq G hv hS K' (by linarith) D.spin.hR
    D.geometry.2.1 D.scale hτ he' he'' hη hη' hF (by norm_num : (0:ℝ) ≤ 24)
    ς ζ (fun z => (hn' z).2)
  exact hi.trans (add_le_add (add_le_add le_rfl ((Thin.price_uniform T hq hp K K' O C₀ ς ζ η' τ
    hg.sq_one hu (numbered ψ) (numbered φ) hn' (by linarith only [hR₀,hR]) hA.small.2).trans
      (hprice.trans (add_le_add le_rfl hcells)))) le_rfl)

end ExactHubbard.Coherent.Thin
