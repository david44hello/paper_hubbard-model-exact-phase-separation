-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinShell
public import ExactHubbard.ThinStrip
public import FixedU.FirstArea
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU.Selected

open WeakExchange Filter Topology
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb GluePrice JointState HotCubes MeasureTheory Filter
open scoped Classical

open ReadingMatch CrudeApply WeakExchange.Geometry
variable {κ : Type} [Fintype κ] {L q m l : ℕ} [NeZero L] {R w η η' τ ς ζ : ℝ} {f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ}
  {O : Region .d3 L} {z : Sites .d3 L}


open Marginal.Cube (areaRate defectRate kineticRate coefficient surplus law badRate emptyRate
  shellCap shellPositive kineticRate_nonneg coefficient_pos charge mean_charge)
variable {a c b C₂ : ℝ}

def cost (T : Choice .d3 L m l) (hp : ValidCellParams L m l) (K : Cells .d3 L R w)
    (O : Region .d3 L) (τ η' ς ζ a c b : ℝ) (hu : nsq f = 1)
    (e : GlueAverage.Draw .d3 L q m l) (_ : Sites .d3 L) :=
  ∑ z ∈ surfaceCubes .d3 q O, charge .d3 ((q:ℝ)/R) w a c b
    (strip T hp O z ς ζ R τ f e.1) (bad T hp K O τ η' hu z e.1) (empty T hp K O τ η' hu z e.1)

lemma cost_eq (T : Choice .d3 L m l) (hp : ValidCellParams L m l) (K : Cells .d3 L R w) (hq : 2 ≤ q)
    (O : Region .d3 L) (τ η' ς ζ a c b : ℝ) (hu : nsq f = 1) :
    GlueAverage.avg hq (cost T hp K O τ η' ς ζ a c b hu) =
      ∑ z ∈ surfaceCubes .d3 q O, (law .d3 L hq m l).mean fun i =>
        charge .d3 ((q:ℝ)/R) w a c b (strip T hp O z ς ζ R τ f i)
          (bad T hp K O τ η' hu z i) (empty T hp K O τ η' hu z i) := by
  unfold GlueAverage.avg cost GlueAverage.draws law CrudeApply.draw
  simp only [Law.mean_const]
  rw [Law.mean_withUniform]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity : (Fintype.card (PartSample Dim.d3.toNat L m l):ℝ) ≠ 0)]
  rw [Law.mean_sum]

set_option maxHeartbeats 850000 in
/-- A single coefficient independent of the width controls the empty
volume. Both high kinetic energy and the bad trace are truncated at cube
volume before summation. The observables here are smooth readings of the
random partition used in the trial. -/
theorem averaged (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 1 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂)
    (he : 0 < η') (he' : 2*η' < rhoStarConst .d3)
    (hη : 0 < η) (hη' : 2*η ≤ cellsEta0 .d3 w η')
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      ∀ {L q m : ℕ} [NeZero L] {κ : Type} [Fintype κ] {S : Region .d3 L} {f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ}
        (hq : 2 ≤ q) (T : Choice .d3 L m l) (hp : ValidCellParams L m l) (_D : Grid .d3 L q)
        (K : Cells .d3 L R w),
        (l:ℝ) ≤ R → S ⊆ corners .d3 L q → CorrectPeriod R (ς*ζ) L →
        1000*w ≤ (q:ℝ)/R → 2*q < L → ∀ hu : nsq f = 1,
        let O := S.biUnion (cube q)
        O.Nonempty →
        GlueAverage.avg hq (cost T hp K O τ η' ς ζ a c b hu) ≤
          GlueAverage.firstPrice q R w (areaRate a c ς C₂) (c*emptyRate .d3)
            (defectRate a c b ς w η) O (recordEmpty T hp hτ q K η f)
            (fun z => recordBeta T hp hτ q K η f z + surplus R C₂ q f z) := by
  filter_upwards [strip_mean hτ hς hpath hshell hz hw hzw h₂,
    eventually_ge_atTop (2:ℝ)] with R hqmean hR
  intro l L q m _ κ _ S f hq T hp D K hl hS hper hs hL hu O ho
  have hr : 0 < R := by linarith
  have h40 : 40*w*R ≤ q := by
    linarith only [(le_div_iff₀ hr).mp hs, mul_pos (zero_lt_one.trans_le hw) hr]
  rw [cost_eq]
  unfold GlueAverage.firstPrice
  refine Finset.sum_le_sum fun z hzs => ?_
  have hz' := (Finset.mem_filter.mp hzs).1
  obtain ⟨hB,hV,hcap⟩ := shell_means T hp D K hq hw hR hL h40 hl hS hτ he he' hη hη' hu hz'
  have hQ := hqmean hq hp D T hS hz' hper (by linarith) hu ho
  have hv := smooth_empty_nonneg T hp hτ q K η f z hr
  have hβ := recordBeta_nonneg T hp hτ q K η f z
  have hX : 0 ≤ surplus R C₂ q f z := le_max_right _ _
  have hh := mean_charge .d3 (law .d3 L hq m l) (by positivity : 0 < (q:ℝ)/R)
    (zero_lt_one.trans_le hw) ha hc hb (kineticRate_nonneg hς h₂)
    (by norm_num [emptyRate] : 0 ≤ emptyRate .d3) (shellPositive (d := .d3)) hv hβ hX
    (fun i _ => mul_nonneg (sq_nonneg _) (CrudeApply.qOn_nonneg ..)) (fun i _ => bad_nonneg T hp K O τ η' hu z i) hcap hQ hB hV
  exact hh

end FixedU.Selected
