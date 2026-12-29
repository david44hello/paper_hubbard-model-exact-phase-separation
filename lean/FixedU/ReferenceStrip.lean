-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReferenceLoad
public import FixedU.FirstSum
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open Crude Whitney Reading WeakExchange.Geometry CrudeApply GlueAverage CellSurface
namespace Marginal.Reference
variable {d : Dim} {L m q l h T n : ℕ} [NeZero L] {M R w C Cang ς ζ τ : ℝ}
    {G : PlaneGrid Dim.d3.toNat L} {O : Region .d3 L}
    {p : Fin Dim.d3.toNat → Fin q → ℝ} {z : Sites .d3 L}
open SecondCrude

abbrev Batch (L n : ℕ) := Sites .d3 L → TJConf (Sites .d3 L) → EuclideanSpace ℂ (Fin n)

def strip (hp : ValidCellParams L m l) (T : ℕ) (O : Region .d3 L) (z : Sites .d3 L)
    (ς ζ R τ : ℝ) (F : Batch L n) (a : Sample .d3 L q m l) (t : Sites .d3 L) :=
  price hp (outerSet T O) z ς ζ R τ (F t) a

def enlargedBound (q : ℕ) (z : Sites .d3 L) (R C : ℝ) (F : Batch L n) :=
  (Outside.unifSiteLaw .d3 L).mean (fun t =>
    R^2 * kinetic .d3 (enlarged .d3 L q z) (F t) +
      occupation .d3 (enlarged .d3 L q z) (F t)) ≤ C * 3^3 * ((q:ℝ)/R)^3

variable {F : Batch L n}

theorem translated (hp : ValidCellParams L m l)
    (hgap : G.HasMinGap h) (hqh : q ≤ 2*h) (hlT : l ≤ T) (hTq : 16*T ≤ q)
    (hO : G.IsBoxUnion O) (hw : IsBoundedShiftLaw Dim.d3.toNat q M p)
    (ha : 0 ≤ Cang) (hτ : 0 < τ)
    (hq : 0 < q) (hqL : q ∣ L) (hz : z ∈ corners .d3 L q)
    (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hzq : ζ * R ≤ (q:ℝ))
    (hR : 3 ≤ R) (hl : 5 ≤ l) (hcut : 1 ≤ ς * ζ * R)
    (hd : 2 ^ dyadicCutoff ς ζ R ∣ L)
    (hlR : sigmaRadius .d3 * (l:ℝ) + 2 ≤ 1/2 * ζ * R)
    (hL : 96 * (3*l) + 8*l + 6 < L)
    (he : errorTerm ζ R τ l ≤ 1/w) (hC : 0 ≤ C)
    (hg : enlargedBound q z R C F)
    (hang : ∀ t : Sites .d3 L, CrudeApply.AngleMean (draw L m l hw) (inside (outerSet T O))
      (fun a => boxAt hp a.2) (boxes (outerSet T O)) (boxes (outerSet T O))
      (cube q z) Cang ς ζ ((q:ℝ)/R) R (dyadicCutoff ς ζ R) l τ (F t)) :
    (Outside.unifSiteLaw .d3 L).mean (fun t =>
      (draw L m l hw).mean (fun a => strip hp T O z ς ζ R τ F a t)) ≤
        stripConstant M Cang ς C / w * ((q:ℝ)/R)^2 := by
  have hR' : 0 < R := by linarith
  have hs := div_pos (Nat.cast_pos.mpr hq : (0:ℝ) < q) hR'
  have hgeo := (second_law hp hq (Nat.le_of_dvd (NeZero.pos L) hqL) hgap hqh hlT hTq
    hO hw hR').C_geo_nonneg
  have hc : 0 < coefficient M Cang ς :=
    crudeConst_pos .d3 (constants_valid .d3 hgeo ha 0) hς
  have herr : 0 ≤ errorTerm ζ R τ l := by
    have := readBondConst_nonneg .d3 zero_lt_one τ
    have := crudeErr_nonneg .d3 (by linarith : 1 ≤ R) l
    unfold errorTerm
    positivity
  have ht (t : Sites .d3 L) := grid_cube hp hgap hqh hlT hTq hO hw ha hτ hq hqL hz
    hς hpath hζ hζ' hzq hR hl hcut hd hlR hL (hang t)
  refine ((Outside.unifSiteLaw .d3 L).mean_le (fun t _ => ht t)).trans ?_
  rw [Law.mean_scale]
  exact (mul_le_mul_of_nonneg_left hg
    (mul_nonneg (div_nonneg hc.le hs.le) herr)).trans (scalar hs hc.le hC he)


end Marginal.Reference

end FixedU
