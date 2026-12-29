-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ReferenceArea
public import WeakExchange.FullChargeDrawScales
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open Crude Whitney Reading WeakExchange.Geometry CrudeApply GlueAverage CellSurface
namespace Marginal.Reference
variable {d : Dim} {L m q l h T n : ℕ} [NeZero L] {M R w C Cang ς ζ τ : ℝ}
    {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}
open SecondCrude

theorem torus_reference_strip (hτ : 0 < τ) (hς : 0 < ς) (hpath : pathConst .d3 * ς ≤ 1/2)
    (hshell : ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4)
    (hz : 0 < ζ) (hw : 4 ≤ w) (hzw : ζ < 1/w) (hC : 0 ≤ C) :
    ∀ᶠ R : ℝ in atTop,
    let l := Exterior.side R
    let T := gap R w
    ∀ {L q m n : ℕ} [NeZero L] {S : Region .d3 L} {z : Sites .d3 L}
      {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
      (_hg : IsLocalGauge (torusGraph 3 L) g) (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
      (φ : Recorded .d3 L n) (hq : 2 ≤ q) (hp : CellParams L m l),
      S ⊆ corners .d3 L q → z ∈ corners .d3 L q → q ∣ L → CorrectPeriod R (ς*ζ) L →
      1000*w ≤ (q:ℝ)/R → load R Finset.univ g φ ≤ C * vol .d3 R (Finset.univ : Region .d3 L) →
      let F : Batch L n := fun t => amplitudes g (φ.shift hu t).ψ
      let O := S.biUnion (cube q)
      let hv := validCellParams_iff_cellParams.mpr hp
      GlueAverage.avg hq (fun a => strip hv T O z ς ζ R τ F (sample a)) ≤
        stripConstant 2 (referenceAngle ς) ς C / w * ((q:ℝ)/R)^2 := by
  filter_upwards [large_scales τ (by norm_num : (2:ℝ)/5 < 9/20)
    (by norm_num : (9:ℝ)/20 < 1/2) hς hz hzw] with R h
  have hR : 3 ≤ R := h.1
  have hr : 0 < R := by linarith
  rw [← FixedWeak.side_eq_ceil_rpow hr.le] at h
  obtain ⟨_,_,hl,h320,hcut,hlR,he⟩ := h
  intro l T L q m n _ S z g u hg hu φ hq hp hS hc hqL hper hs hφ F O hv
  have hq0 : 0 < q := by omega
  have hq' := Nat.le_of_dvd (NeZero.pos L) hqL
  have hrq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hr).mp (show 1 ≤ (q:ℝ)/R by linarith)
  have hlq : 320*l ≤ q := by exact_mod_cast h320.trans hrq
  have hL : 96 * (Dim.d3.toNat*l) + 8*l + 6 < L := by
    change 96*(3*l) + 8*l + 6 < L
    have := hv.l_pos
    omega
  have hz' : ζ ≤ 1 := hzw.le.trans ((one_div_le_one_div_of_le zero_lt_one
    (show 1 ≤ w by linarith)).trans (by norm_num))
  have hzq := (mul_le_of_le_one_left hr.le hz').trans hrq
  have hzL : 1/4 * (ζ*R) + 6 < (L:ℝ) := by
    have hq10 : (10:ℝ) ≤ q := by have := hv.l_pos; exact_mod_cast (by omega : 10 ≤ q)
    linarith only [hzq,hq10,Nat.cast_le (α := ℝ) |>.mpr hq']
  have hd := cutoff_dvd hper (dvd_refl L)
  obtain ⟨ht,ht',_⟩ := gap_bounds (by linarith : 1 ≤ R) hw
    (by linarith [(Nat.cast_nonneg (α := ℝ) (Exterior.side R))] : (Exterior.side R:ℝ) ≤ R) hs
  have ht₀ : l ≤ T := by change l ≤ gap R w; omega
  have hgeo := second_law hv hq0 hq'
    (cornerPlaneGrid_hasMinGap (d := Dim.d3.toNat) hq0 hqL) (by omega) ht₀ ht'
    (cornerPlaneGrid_isBoxUnion .d3 hq0 hqL hS) (quarticIsBoundedShiftLaw _ hq) hr
  obtain ⟨hk,hk'⟩ := dyadicCutoff_spec hcut

  have hload : enlargedBound q z R C F := enlarged_load (d := .d3) (L := L) hg hu hr hq0 hqL hC φ hφ hc
  rw [avg_sample hq (strip hv T O z ς ζ R τ F)]
  refine translated hv (cornerPlaneGrid_hasMinGap (d := Dim.d3.toNat) hq0 hqL) (by omega)
    ht₀ ht' (cornerPlaneGrid_isBoxUnion .d3 hq0 hqL hS) (quarticIsBoundedShiftLaw _ hq)
    (referenceAngle_nonneg hς) hτ hq0 hqL hc hς hpath hz hz' hzq hR hl hcut hd hlR hL he hC hload ?_
  intro t
  exact reading_angle hς hshell (by positivity : 0 < (q:ℝ)/R)
    hz hz' hR (by omega : 4 ≤ l) hd hk hk' hlR hL hzL hτ
    (fun a _ x hx => (exterior hv (outerSet T O) a x).mp hx)
    (fun a _ => partition hv a.2 (by omega) _)
    (fun a _ => boxes_disjoint (outerSet T O) a hv)
    (fun a _ => boxes_size (outerSet T O) a hv) hgeo (cube q z) (F t)


end Marginal.Reference

end FixedU
namespace WeakExchange.FullCharge
open HubbardCoexistence HubbardFerro HubbardSurface GluePrice JointState HotCubes
open HubbardTexture (sq2)
open scoped Classical

open HubbardCoexistence.Phys MeasureTheory CellSurface GlueAverage
open WeakExchange.Geometry CrudeApply

variable {d : Dim} {L q p l kc h k : ℕ} [NeZero L]
  {R w ς ζ η μ τ : ℝ} {I O S : Region d L} {f g : Wave d L}

theorem torus_draw_thresholds (d : Dim) (hw : 24 ≤ w) (hς : 0 < ς) (hs : ς < 1)
    (hζ : 0 < ζ) (hζw : ζ*w ≤ 1/100) :
    ∃ η₀ δ R₀ : ℝ, 0 < η₀ ∧ 0 < δ ∧ 2 ≤ R₀ ∧
      ∀ {L q l : ℕ} [NeZero L] {R η μ : ℝ},
        R₀ ≤ R → η ≤ η₀ → 0 ≤ μ → |μ-kappaConst d| ≤ δ →
        2*q < L → q ∣ L → 1000*w ≤ (q:ℝ)/R →
        w^2 ≤ (l:ℝ) → (2*(l:ℝ)+6)*w ≤ R → CorrectPeriod R (ς*ζ) L →
        DrawScales d L q l R w ς ζ η μ (Crude.dyadicCutoff ς ζ R) := by
  obtain ⟨η₀,δ,R₀,he,hδ,hr,hd₁,hrζ,hcell⟩ := dyadic_thresholds d hw hς hs hζ hζw
  refine ⟨min η₀ (FullKeepMany.tolerance d ς ζ),δ,R₀,
    lt_min he (FullKeepMany.tolerance_pos ..),hδ,hr,?_⟩
  intro L q l _ R η μ hR hη hμ hm h2q hd hq hl hsmall hper
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hη
  have hr0 : 0 < R := by linarith
  have h40 : 40*w*R ≤ q := by
    linarith only [(le_div_iff₀ hr0).mp hq,Nat.cast_nonneg (α := ℝ) q]
  obtain ⟨_,_,H,hb⟩ := hcell hR h40 h2q h₁ hm (cutoff_dvd hper (dvd_refl L))
  exact ⟨H,hb,hμ,hm.trans hd₁,hζw,hrζ.trans hR,h₂,h2q,hd,hq,hl,hsmall⟩

end WeakExchange.FullCharge
