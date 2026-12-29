-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlacementEstimate
public import WeakExchange.SecondCrudeBVCells
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

open scoped Classical
open JointState SecondCrude.BV
/- Generalization of [J] SecondCrudeBVFixed to both dimensions and
arbitrary complex records. -/
namespace Marginal.RefCells
variable {d : Dim} {L q m l T k : ℕ} [NeZero L] {R w τ η η' A ς ζ : ℝ}
  {K : Cells d L R w} {S O : Region d L} {g : TJConf (Sites d L) → EuclideanSpace ℂ (Fin k)} {z : Sites d L}

abbrev Part (d : Dim) (L m l : ℕ) := PartSample d.toNat L m l
abbrev Shifts (d : Dim) (q : ℕ) := ShiftSample d.toNat q
abbrev Sample (d : Dim) (L q m l : ℕ) := CrudeApply.Sample d L q m l

def law (d : Dim) (hq : 2 ≤ q) := shiftLaw (quarticIsBoundedShiftLaw d.toNat hq)

def region (T : ℕ) (O : Region d L) (a : Sample d L q m l) :=
  secondSurface m l T O (shiftToSite a.1) a.2

lemma thick (D : Grid d L q) (hp : ValidCellParams L m l)
    (hlT : l ≤ T) (hTq : 16*T ≤ q) (hS : S ⊆ corners d L q)
    (a : Sample d L q m l) :
    ThickBoxes d q (region T (S.biUnion (cube q)) a)ᶜ := by
  obtain ⟨U, he, hu⟩ := (secondSurface_box_union_sides hp a.2
    (cornerPlaneGrid_hasMinGap (d := d.toNat) D.positive D.divides)
    (by omega) hlT hTq (cornerPlaneGrid_isBoxUnion d D.positive D.divides hS)
    (shiftToSite a.1)).2
  unfold region
  rw [he]
  have hqL := Nat.le_of_dvd (NeZero.pos L) D.divides
  refine thickBoxes_of_box_cover (by omega) fun x hx => ?_
  obtain ⟨B,hB,hxB⟩ := Finset.mem_biUnion.mp hx
  exact ⟨⟨B.corner,B.side⟩,hxB,Finset.subset_biUnion_of_mem TorusBox.sites hB,hu B hB⟩

/-- The cell cost can depend on the second partition, which stays fixed
throughout this average over the common shift. -/
lemma active_mean (hq : 2 ≤ q) (D : Grid d L q) (hp : ValidCellParams L m l)
    (hR : 0 < R) (hw : 1 ≤ w) (hl : (l:ℝ) ≤ R) (hT : (T:ℝ) ≤ 11*w*R)
    (hk : K.k ≤ q) (hS : S ⊆ corners d L q) (hz : z ∈ corners d L q)
    (u : Part d L m l) (F : Sites d L → ℝ) (hF : ∀ x, 0 ≤ F x) :
    let O := S.biUnion (cube q)
    let I := fun v : Shifts d q => region T O (v,u)
    (∀ v, (I v).Nonempty) →
    (law d hq).mean (fun v => ∑ x ∈ cubeActiveCells K q (I v) z, F x) ≤
      (240*w / ((q:ℝ)/R)) * ∑ x ∈ K.inside (enlarged d L q z), F x := by
  intro O I hi
  let Y := K.inside (enlarged d L q z)
  let f := fun (x : Sites d L) (v : Shifts d q) =>
    F x * (if (I v).Nonempty ∧ x ∈ cubeActiveCells K q (I v) z then (1:ℝ) else 0)
  have he (v : Shifts d q) : (∑ x ∈ cubeActiveCells K q (I v) z, F x) = ∑ x ∈ Y, f x v := by
    simp only [f, hi v, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
    rw [Finset.inter_eq_right.mpr (cubeActiveCells_subset_inside_enlarged D K hk _ hz)]
  simp_rw [he]
  rw [Law.mean_sum _ Y f, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only [f]
  rw [Law.mean_scale, mul_comm _ (F x)]
  refine mul_le_mul_of_nonneg_left ?_ (hF x)
  have hh := prob_active hp D hR hw hl hT K hS
    (quarticIsBoundedShiftLaw d.toNat hq) u z x
  refine hh.trans ?_
  refine div_le_div_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg _) hR.le)
  cases d <;> norm_num [Dim.toNat] <;> linarith

/-- A partial-label expectation on the actual second side. -/
def read (hp : ValidCellParams L m l) (T : ℕ) (O : Region d L) (τ : ℝ)
    (hg : nsq g = 1) (hi : ∀ a : Sample d L q m l, (region T O a).Nonempty)
    (F : Region d L → Pair d L → ℝ) (a : Sample d L q m l) :=
  let B := ExteriorBoxes.snapped hp (outerSet T O) (shiftToSite a.1) a.2 (hi a)
  let r := B.side τ hg
  ∫ ω, r.mass ω * F (region T O a) (r.pair ω) ∂readMeasure (region T O a) τ B.family ↥B.family

def bad (K : Cells d L R w) (η' : ℝ) (q : ℕ) (z : Sites d L) (I : Region d L)
    (p : Pair d L) := badSample K η' q I p z

def empty (K : Cells d L R w) (η' : ℝ) (q : ℕ) (z : Sites d L) (I : Region d L)
    (p : Pair d L) := emptySample K η' q I p z

def setup (hp : ValidCellParams L m l) (hτ : 0 < τ) (g : TJConf (Sites d L) → EuclideanSpace ℂ (Fin k)) (u : Part d L m l) :=
  (partReadCells hp u).setup hτ (coordAmp g)

/-- Compare both exterior statistics on a draw with the same complete
smooth reading, independent of the position of the boundary. -/
lemma per_draw (hp : ValidCellParams L m l) (K : Cells d L R w)
    (hw : 1 ≤ w) (hR : 1 ≤ R) (hL : 80*w*R ≤ (L:ℝ)) (hq : 40*w*R ≤ (q:ℝ))
    (hτ : 0 < τ) (ha : 0 < η') (hb : 2*η' < rhoStarConst d)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 d w η')
    (hg : nsq g = 1) (hi : ∀ a : Sample d L q m l, (region T O a).Nonempty)
    (a : Sample d L q m l) (hE : ThickBoxes d q (region T O a)ᶜ) (z : Sites d L) :
    let M := setup hp hτ g a.2
    let c := cellsTypesConst d w (2*η)
    let Y := cubeActiveCells K q (region T O a) z
    read hp T O τ hg hi (bad K η' q z) a ≤ c * ∑ x ∈ Y, badCell M K (2*η) x ∧
    read hp T O τ hg hi (empty K η' q z) a ≤
      w^(d.toNat-1) * ∑ x ∈ Y, (2 * emptyCell M K (2*η) x + c * badCell M K (2*η) x) := by
  intro M c Y
  have ht := snapped_cubeB_cubeV_le_partReadCells K hw hR hL hq hp (outerSet T O)
    (shiftToSite a.1) a.2 (hi a) hE hτ ha hb (by linarith : 0 < 2*η) he
    hg z
  have hn : 0 ≤ c := (cellsTypesConst_pos d (zero_le_one.trans hw) (by linarith : 0 < 2*η)).le
  refine ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith : 0 ≤ w) (d.toNat-1)))⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (cubeEmptyShellCells_subset_cubeActiveCells hw K q
    (region T O a) z) fun x _ _ => add_nonneg
      (mul_nonneg zero_le_two (empty_nn M K (2*η) x)) (mul_nonneg hn (bad_nn M K (2*η) x))

end Marginal.RefCells

end FixedU
