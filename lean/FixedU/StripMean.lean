-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ShellMeans
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

/- The first strip estimate uses the angle theorem of [J] at the
original three-cube kinetic region, for all finite complex families. -/
namespace Marginal.Cube
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb GluePrice JointState HotCubes MeasureTheory Filter
open scoped Classical

open ReadingMatch CrudeApply WeakExchange.Geometry
variable {κ : Type} [Fintype κ] {L q m l : ℕ} [NeZero L] {R w η η' τ ς ζ : ℝ} {f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ}
  {O : Region .d3 L} {z : Sites .d3 L}

open Crude

def angleRate (ς : ℝ) := WeakExchange.AngleMean.angleMeanConst .d3 (geoConst .d3 2) ς

def coefficient (ς : ℝ) :=
  crudeConst .d3 (constants .d3 (geoConst .d3 2) (angleRate ς) 0) ς

def kineticRate (ς C₂ : ℝ) := coefficient ς * (28*C₂ + 27*occC .d3)

lemma coefficient_pos (hς : 0 < ς) : 0 < coefficient ς := by
  have hg : 0 ≤ geoConst .d3 2 := by unfold geoConst; positivity
  exact crudeConst_pos .d3 (constants_valid .d3 hg
    (WeakExchange.AngleMean.angleMeanConst_nonneg .d3 hg hς) 0) hς

lemma kineticRate_nonneg {C₂ : ℝ} (hς : 0 < ς) (h₂ : 0 ≤ C₂) :
    0 ≤ kineticRate ς C₂ := by
  have := occC_pos .d3
  have := coefficient_pos hς
  unfold kineticRate
  positivity

def surplus (R C₂ : ℝ) (q : ℕ) (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ) (z : Sites .d3 L) :=
  max (R^2 * kinetic .d3 (enlarged .d3 L q z) f - C₂*((q:ℝ)/R)^3) 0

/-- This is the price of the first strip, including the boundary bonds.
The read-space version is equal to this price by `CrudeApply.sidePrice_eq`. -/
def strip (hp : ValidCellParams L m l) (O : Region .d3 L) (z : Sites .d3 L)
    (ς ζ R τ : ℝ) (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ) (a : Sample .d3 L q m l) :=
  price hp O z ς ζ R τ f a


theorem strip_mean {C₂ : ℝ}
    (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 1 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      ∀ {L q m : ℕ} [NeZero L] {κ : Type} [Fintype κ] {S : Region .d3 L} {z : Sites .d3 L} {f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ}
        (hq : 2 ≤ q) (hp : ValidCellParams L m l) (_D : Grid .d3 L q),
        S ⊆ corners .d3 L q → z ∈ corners .d3 L q →
        CorrectPeriod R (ς*ζ) q → 1 ≤ (q:ℝ)/R → nsq f = 1 →
        let O := S.biUnion (cube q)
        O.Nonempty →
        (law .d3 L hq m l).mean (strip hp O z ς ζ R τ f) ≤
          kineticRate ς C₂/w*((q:ℝ)/R)^2 + 28*coefficient ς/((q:ℝ)/R)*surplus R C₂ q f z := by
  have hς' : ς < 1 := by
    linarith [mul_le_mul_of_nonneg_right (three_le_pathConst .d3) hς.le]
  filter_upwards [hot_at_side (by norm_num : (0:ℝ) ≤ 2) hτ hς hpath hshell hz hw hzw h₂,
    large_scales τ (by norm_num : (2:ℝ)/5 < 9/20) (by norm_num : (9:ℝ)/20 < 1/2) hς hz hzw]
    with R hh hr
  have hr' : 0 < R := by linarith only [hr.1]
  rw [← FixedWeak.side_eq_ceil_rpow hr'.le] at hr
  intro l L q m _ κ _ S z f hq hp D hS hcorner hper hs hu O ho
  have hd := GlueAverage.cutoff_dvd hper D.divides
  obtain ⟨hi,hprice,_⟩ := hh hp
    (cornerPlaneGrid_hasMinGap (d := Dim.d3.toNat) D.positive D.divides) (by omega)
    (cornerPlaneGrid_isBoxUnion .d3 D.positive D.divides hS) ho
    (quarticIsBoundedShiftLaw _ hq) D.positive D.divides hcorner hs hd
    hu
  have hl : 5 ≤ l := hr.2.2.1
  have hL := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr').mp hs
  have hlq : 320*l ≤ q := by exact_mod_cast hr.2.2.2.1.trans hRq
  rw [sidePrice_eq hp _ hi hl (by omega) hd hς hς' z τ] at hprice
  exact hprice


end Marginal.Cube

end FixedU
