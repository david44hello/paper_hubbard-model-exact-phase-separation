-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideInputs
public import WeakExchange.GridBuild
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

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open WeakExchange WeakExchange.CellSurface WeakExchange.JointState WeakExchange.ReadingMatch
open SquareTJ SquareTJ.Statements2D
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder Classical
open FixedU.Marginal
namespace PlanarCost
variable {L p l q n : ℕ} [NeZero L] [NeZero p] {R w τ η θ : ℝ} {f : Family (Fin n) L}
    {P : PartDraw .d2 L p l} {I : Region .d2 L}

open WeakExchange.Geometry GlueAverage HotCubes
variable {O : Region .d2 L} {z : Sites .d2 L}

omit [NeZero p] in
lemma as_shifts (hq : 2 ≤ q) (A : Placement L q p l → ℝ) :
    (section8JointLaw2D hq p l).mean A =
      (uniformLaw (PartDraw .d2 L p l)).mean fun P => (RefCells.law .d2 hq).mean fun v => A (v,P) := by
  refine Eq.trans ?_ (Law.means_commute (RefCells.law .d2 hq) (uniformLaw (PartDraw .d2 L p l))
    (fun v P => A (v,P)))
  refine (Law.mean_withUniform (RefCells.law .d2 hq) (PartDraw .d2 L p l) A).trans ?_
  refine congrArg (RefCells.law .d2 hq).mean (funext fun t => ?_)
  simp only [Law.mean,uniformLaw,Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  ring

lemma thick (hp : CellParams L p l) (hq : 2 ≤ q) (hd : q ∣ L)
    (hw : 24 ≤ w) (hr : 1 ≤ R) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hO : EitherSurface R w q O) (x : Placement L q p l) :
    ThickBoxes .d2 q (snap O x)ᶜ := by
  obtain ⟨D⟩ := grid_nonempty_of_dvd .d2 L q hd
  have hqL := Nat.le_of_dvd (NeZero.pos L) hd
  obtain ⟨hg,hgq,_⟩ := gap_bounds hr (by linarith only [hw]) hl hs
  have hv := validCellParams_iff_cellParams.mpr hp
  have he : snappedSurface p l O (shiftToSite x.1) x.2 = snap O x := snapped_eq ..
  rw [← he]
  obtain ⟨S,hS,rfl|rfl⟩ := hO
  · obtain ⟨U, he, hu⟩ := (snappedSurface_box_union_sides hv x.2
      (cornerPlaneGrid_hasMinGap (d := Dim.d2.toNat) D.positive D.divides)
      (by omega : q ≤ 2*q) (by omega) (cornerPlaneGrid_isBoxUnion .d2 D.positive D.divides hS)
      (shiftToSite x.1)).2
    rw [he]
    refine thickBoxes_of_box_cover (by omega) fun y hy => ?_
    obtain ⟨B,hB,hyB⟩ := Finset.mem_biUnion.mp hy
    exact ⟨⟨B.corner,B.side⟩,hyB,Finset.subset_biUnion_of_mem TorusBox.sites hB,hu B hB⟩
  · exact RefCells.thick D hv (show l ≤ gap R w by omega) hgq hS x

lemma active (hq : 2 ≤ q) (D : Grid .d2 L q) (hp : CellParams L p l)
    (hw : 24 ≤ w) (hr : 1 ≤ R) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (K : Cells .d2 L R w) (hk : K.k ≤ q) (hO : EitherSurface R w q O)
    (hz : z ∈ corners .d2 L q) (P : PartDraw .d2 L p l)
    (hn : ∀ t : ShiftDraw .d2 q, (snap O (t,P)).Nonempty)
    (F : Sites .d2 L → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (RefCells.law .d2 hq).mean (fun t => ∑ x ∈ cubeActiveCells K q (snap O (t,P)) z, F x) ≤
      (240*w/((q:ℝ)/R)) * ∑ x ∈ K.inside (enlarged .d2 L q z), F x := by
  have hR := zero_lt_one.trans_le hr
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hv := validCellParams_iff_cellParams.mpr hp
  let Y := K.inside (enlarged .d2 L q z)
  let G := fun (x : Sites .d2 L) (t : ShiftDraw .d2 q) =>
    F x * (if (snap O (t,P)).Nonempty ∧ x ∈ cubeActiveCells K q (snap O (t,P)) z then (1:ℝ) else 0)
  have he (v : ShiftDraw .d2 q) : (∑ x ∈ cubeActiveCells K q (snap O (v,P)) z, F x) = ∑ x ∈ Y, G x v := by
    simp only [G,hn v,true_and,mul_ite,mul_one,mul_zero,Finset.sum_ite_mem]
    rw [Finset.inter_eq_right.mpr (cubeActiveCells_subset_inside_enlarged D K hk _ hz)]
  simp_rw [he]
  rw [Law.mean_sum _ Y G,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only [G]
  rw [Law.mean_scale,mul_comm _ (F x)]
  refine mul_le_mul_of_nonneg_left ?_ (hF x)
  have hsnap (t : ShiftDraw .d2 q) : snap O (t,P) = snappedSurface p l O (shiftToSite t) P :=
    (snapped_eq ..).symm
  simp_rw [hsnap]
  obtain ⟨S,hS,rfl|rfl⟩ := hO
  · refine (shiftLaw_prob_mem_cubeActiveCells_le hv D hR (zero_le_one.trans hw1) K hS
      (quarticIsBoundedShiftLaw Dim.d2.toNat hq) P z x).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h4 : 4*(l:ℝ)/R ≤ 4 := (div_le_iff₀ hR).mpr (by linarith only [hl])
    norm_num [Dim.toNat]
    linarith only [h4,hw1]
  · have hT := (gap_bounds hr (by linarith only [hw]) hl hs).2.2.1
    refine (SecondCrude.BV.prob_active hv D hR hw1 hl hT K hS
      (quarticIsBoundedShiftLaw Dim.d2.toNat hq) P z x).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    norm_num [Dim.toNat]
    linarith only [hw1]

end PlanarCost

end ExactHubbard.Coherent
