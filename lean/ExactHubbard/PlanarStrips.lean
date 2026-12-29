-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideInputs
public import FixedU.Crude55Defs
public import ExactHubbard.SurfaceRegister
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

namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open Geometry SquareTJ.Crude55

lemma domain (hq : 2 ≤ q) (hp : CellParams L p l) (hd : q ∣ L) (hw : 24 ≤ w)
    (hr : 1 ≤ R) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hO : EitherSurface R w q O) : StripDomain q p l O := by
  have hv := validCellParams_iff_cellParams.mpr hp
  have hq0 : 0 < q := by omega
  have hL := Nat.le_of_dvd (NeZero.pos L) hd
  have hg := cornerPlaneGrid_hasMinGap (d := Dim.d2.toNat) hq0 hd
  obtain ⟨hg1,hg2,_,_,_⟩ := gap_bounds hr (by linarith only [hw]) hl hs
  have h8 : 8*l ≤ q := by omega
  have hq4L : q ≤ 4*L := by omega
  have hcast : (16:ℝ)*(gap R w:ℝ) ≤ q := by exact_mod_cast hg2
  have hlc : (2:ℝ)*l ≤ gap R w := by exact_mod_cast hg1
  obtain ⟨S,hS,h⟩ := hO
  have hgrid := cornerPlaneGrid_isBoxUnion .d2 hq0 hd hS
  let X := S.biUnion (cube q)
  constructor
  · intro hq'
    refine ⟨X,?_⟩
    change SurfaceLaw .d2 0 0 24 q X (Exterior.law hq' p l O)
    rw [← placement_eq]
    rcases h with rfl|rfl
    · exact placement_surfaceLaw hv hq0 hL hg (by omega) h8
        (by linarith only [hcast,hlc,Nat.cast_nonneg (α := ℝ) q]) hgrid
        (quarticIsBoundedShiftLaw 2 hq') (by norm_num [Dim.toNat]) (by norm_num)
    · rw [← secondPlacement_eq_placement_outerSet]
      exact (secondPlacement_surfaceLaw hv hq0 hL hg (by omega) (by omega) hg2
        (by push_cast; linarith only [hcast,hlc,Nat.cast_nonneg (α := ℝ) q]) hgrid
        (quarticIsBoundedShiftLaw 2 hq') (by norm_num [Dim.toNat]) (by norm_num)).1
  · refine ⟨?_,S,hS,h.imp_right (fun he => ⟨gap R w,by omega,hg2,he⟩)⟩
    intro v P
    rw [← snapped_eq]
    have ht : ∃ U : Finset (TorusBox Dim.d2.toNat L),
        (snappedSurface p l O v P)ᶜ = U.biUnion TorusBox.sites ∧
          ∀ B ∈ U, ∀ i, q ≤ 4*B.side i := by
      rcases h with rfl|rfl
      · exact (snappedSurface_box_union_sides hv P hg (by omega : q ≤ 2*q) h8 hgrid v).2
      · exact (secondSurface_box_union_sides hv P hg (by omega : q ≤ 2*q) (by omega) hg2 hgrid v).2
    obtain ⟨U,he,hu⟩ := ht
    rw [he]
    refine thickBoxes_of_box_cover hq4L fun y hy => ?_
    obtain ⟨B,hB,hyB⟩ := Finset.mem_biUnion.mp hy
    exact ⟨⟨B.corner,B.side⟩,hyB,Finset.subset_biUnion_of_mem TorusBox.sites hB,hu B hB⟩

theorem strips {α c₀ : ℝ} (hα : α < 1/(Real.pi-1)) (h₀ : 0 < c₀) (h₁ : c₀ ≤ 1/100)
    (h : PlanarStripBound α c₀) : TwoStrips α c₀ := by
  obtain ⟨ς,C,hς,hς4,hC,hmain⟩ := h hα h₀ h₁
  refine ⟨ς,C,hς,hς4,hC,?_⟩
  intro w hw ζ n hn hn' S _
  have hz : 0 < ζ := div_pos h₀ (by linarith only [hw])
  obtain ⟨ε,_,he,hh⟩ := hmain w (by linarith only [hw]) n hn hn'
  filter_upwards [hh,he.eventually (gt_mem_nhds hz),small_lengths hw,eventually_ge_atTop (1:ℝ)]
    with R hR heR hlen hr
  intro l l₁ s₀ q kc hq hs hi _ hlo hhi hdiv W hWn hWs hWα hWδ
  have hrl : (l:ℝ) ≤ R := by
    have hu : (2*(l:ℝ)+6)*w ≤ R := hlen.2
    nlinarith only [hu,hw,Nat.cast_nonneg (α := ℝ) l]
  refine Eventually.of_forall ?_
  intro L _ ht hd heq p p₁ _ _ hp hp₁ O hO i hi' n' f _
  have hpt (j : Fin n') := hR s₀ q kc hq hi ⟨hlo,hhi⟩ W hWn hWs hWα hWδ L ht hd (hdiv.trans hd)
    heq p p₁ hp hp₁ O (domain hq hp hd hw hr hrl hs hO) i hi' (fun x => f x j)
  let Y := Absorb.fiveCube .d2 L q i
  let π := section8JointLaw2D (L := L) hq p l
  let s := (q:ℝ) / R
  have ha (j : Fin n') :
      π.mean (fun z => R^2 * crudeQ2DC ς ζ R kc z.2 (snap O z) (cube q i) (fun x => f x j)) ≤
      C/s * ((ζ+ζ)*(cubeKineticC R q (fun x => f x j) i + occupation .d2 Y (fun x => f x j)) +
        ζ⁻¹ * D_pos_physC p₁ l₁ q W R (fun x => f x j) i) := by
    have hs : 0 < s := div_pos (by positivity) (by linarith)
    refine (hpt j).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (div_nonneg hC.le hs.le))
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl heR.le)
      (add_nonneg (mul_nonneg (sq_nonneg _) (Crude.kinetic_nonneg .d2 _ _)) (Crude.occupation_nonneg .d2 _ _))
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => ha j)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib,occupation_register Y f] at hb
  unfold StripPrice strip stripSum
  simp only [Finset.mul_sum,Law.mean_sum]
  exact hb

end PlanarCost

end ExactHubbard.Coherent
