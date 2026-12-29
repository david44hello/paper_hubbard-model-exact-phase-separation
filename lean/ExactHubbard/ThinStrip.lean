-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThinPlacement
public import FixedU.StripMean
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

open Crude

open WeakExchange.ReadingMatch.Restricted WeakExchange.AngleMean
open FixedU.Marginal.Cube (kineticRate coefficient coefficient_pos surplus angleRate law)
def strip (T : Choice .d3 L m l) (hp : ValidCellParams L m l) (O : Region .d3 L) (z : Sites .d3 L)
    (ς ζ R τ : ℝ) (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ) (a : Sample .d3 L q m l) :=
  R^2 * qOn (inside O a) (boxAt hp a.2) (boxes O a) (cube q z) ς ζ R
    (dyadicCutoff ς ζ R) τ (selection (boxes O a) (T a.2)) f


theorem strip_mean {C₂ : ℝ}
    (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 1 ≤ w) (hzw : ζ < 1/w) (h₂ : 0 ≤ C₂) :
    ∀ᶠ R : ℝ in atTop,
      let l := Exterior.side R
      ∀ {L q m : ℕ} [NeZero L] {κ : Type} [Fintype κ] {S : Region .d3 L} {z : Sites .d3 L} {f : TJConf (Sites .d3 L) → EuclideanSpace ℂ κ}
        (hq : 2 ≤ q) (hp : ValidCellParams L m l) (_D : Grid .d3 L q) (T : Choice .d3 L m l),
        S ⊆ corners .d3 L q → z ∈ corners .d3 L q →
        CorrectPeriod R (ς*ζ) L → 1 ≤ (q:ℝ)/R → nsq f = 1 →
        let O := S.biUnion (cube q)
        O.Nonempty →
        (law .d3 L hq m l).mean (strip T hp O z ς ζ R τ f) ≤
          kineticRate ς C₂/w*((q:ℝ)/R)^2 + 28*coefficient ς/((q:ℝ)/R)*surplus R C₂ q f z := by
  have hς' : ς < 1 := by
    linarith [mul_le_mul_of_nonneg_right (three_le_pathConst .d3) hς.le]
  filter_upwards [large_scales τ (by norm_num : (2:ℝ)/5 < 9/20)
    (by norm_num : (9:ℝ)/20 < 1/2) hς hz hzw,eventually_ge_atTop (0:ℝ)] with R hr hr0
  rw [← FixedWeak.side_eq_ceil_rpow hr0] at hr
  intro l L q m _ κ _ S z f hq hp D T hS hc hper hs hu O _
  have hd := GlueAverage.cutoff_dvd hper (dvd_refl L)
  obtain ⟨hR,ho,hl,h320,hcut,hlR,he⟩ := hr
  have hR' : 0 < R := by linarith
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hR').mp hs
  have hq' : 320*l ≤ q := by exact_mod_cast h320.trans hRq
  have hζ : ζ ≤ 1 := hzw.le.trans ((one_div_le_one_div_of_le zero_lt_one hw).trans (by norm_num))
  have hzq : ζ*R ≤ (q:ℝ) := (mul_le_of_le_one_left hR'.le hζ).trans hRq
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  have hL : 96 * (3*l) + 8*l + 6 < L := by omega
  have hzL : 1/4 * (ζ*R) + 6 < (L:ℝ) := by
    have hq0 : (10:ℝ) ≤ q := by exact_mod_cast (by omega : 10 ≤ q)
    linarith only [hzq,hq0,Nat.cast_le (α := ℝ) |>.mpr hqL]
  obtain ⟨hk,hk'⟩ := dyadicCutoff_spec hcut
  let P (a : Sample .d3 L q m l) := selection (boxes O a) (T a.2)
  let hwt := quarticIsBoundedShiftLaw Dim.d3.toNat hq
  let π := draw L m l hwt
  have hdis (a) (_ : 0 < π.weight a) : (P a : Set (Region .d3 L)).PairwiseDisjoint id :=
    fun _ hD _ hE hne => boxes_disjoint O a hp (Finset.mem_filter.mp hD).1
      (Finset.mem_filter.mp hE).1 hne
  have hsz (a) (_ : 0 < π.weight a) (B) (hB : B ∈ P a) : l ^ Dim.d3.toNat ≤ B.card :=
    boxes_size O a hp B (Finset.mem_filter.mp hB).1
  have hgap := cornerPlaneGrid_hasMinGap (d := Dim.d3.toNat) D.positive D.divides
  have hO := cornerPlaneGrid_isBoxUnion .d3 D.positive D.divides hS
  have hgeo := cell_law hR' D.positive hqL hp hgap (by omega) (by omega) hO hwt
  have ha := angleMeanConst_nonneg .d3 hgeo.C_geo_nonneg hς
  have hang := reading_angle hς hshell (zero_lt_one.trans_le hs) hz hζ hR (by omega : 4 ≤ l)
    hd hk hk' hlR hL hzL hτ (fun a _ x hx => (exterior hp O a x).mp hx)
    (fun a _ => partition hp a.2 (by omega) _) hdis hsz
    (angle_event hp D.positive hqL hgap (by omega) (by omega) hO hwt
      (zero_lt_one.trans_le hs) hR' (div_mul_cancel₀ _ hR'.ne').le) (cube q z) f
  have h := gridCube ha hτ D.positive D.divides hc hς hpath hz hζ hzq hR hl hcut hd hlR hL
    (fun a _ => exterior hp O a) (fun a _ => partition hp a.2 (by omega) _)
    (fun a _ => spacing hp a.2 (by omega)) hdis hsz hgeo hang
  have hn := occupation_enlarged (by omega : 3 ≤ L) D.positive D.divides hc ho hs f
  rw [hu,mul_one,show Dim.d3.toNat = 3 by rfl,show (3:ℝ)^3 = 27 by norm_num] at hn
  have hc' := crudeConst_pos .d3 (constants_valid .d3 hgeo.C_geo_nonneg ha τ) hς
  have hrb := Reading.readBondConst_nonneg .d3 zero_lt_one τ
  have herr := crudeErr_nonneg .d3 (by linarith : 1 ≤ R) l
  exact h.trans (scalar_cap (zero_lt_one.trans_le hs) hw hc'.le (by positivity)
    he h₂ (occC_pos .d3).le hn)

end FixedU.Selected
