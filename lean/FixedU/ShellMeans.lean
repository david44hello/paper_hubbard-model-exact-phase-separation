-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlacementEstimate
public import FixedU.FirstPoint
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

/- This extends the [J] FirstRead and FirstMean proofs to general
finite complex records and to area powers in both dimensions. -/
namespace Marginal.Cube
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open CellSurface Absorb GluePrice JointState HotCubes MeasureTheory Filter
open scoped Classical

open ReadingMatch CrudeApply WeakExchange.Geometry
variable {d : Dim} {κ : Type} [Fintype κ] {L q m l : ℕ} [NeZero L] {R w η η' τ ς ζ : ℝ} {f : TJConf (Sites d L) → EuclideanSpace ℂ κ}
  {O : Region d L} {z : Sites d L}

def bad (hp : ValidCellParams L m l) (K : Cells d L R w) (O : Region d L)
    (τ η' : ℝ) (hu : nsq f = 1) (z : Sites d L) (a : Sample d L q m l) : ℝ :=
  let I := inside O a
  if hi : I.Nonempty then
    let r := primary hp O a τ hu hi
    cubeB (readMeasure I τ (boxes O a) ↥(boxes O a)) r.mass K η' q I r.pair z
  else 0

def empty (hp : ValidCellParams L m l) (K : Cells d L R w) (O : Region d L)
    (τ η' : ℝ) (hu : nsq f = 1) (z : Sites d L) (a : Sample d L q m l) : ℝ :=
  let I := inside O a
  if hi : I.Nonempty then
    let r := primary hp O a τ hu hi
    cubeV (readMeasure I τ (boxes O a) ↥(boxes O a)) r.mass K η' q I r.pair z
  else 0

lemma bad_nonneg (hp : ValidCellParams L m l) (K : Cells d L R w) (O : Region d L)
    (τ η' : ℝ) (hu : nsq f = 1) (z : Sites d L) (a : Sample d L q m l) :
    0 ≤ bad hp K O τ η' hu z a := by
  unfold bad
  dsimp only
  split
  · exact cubeB_nonneg _ (fun _ => nsqSide_nonneg _) _ _ _ _ _ _
  · exact le_rfl

lemma smooth_empty_nonneg (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (q : ℕ) (K : Cells d L R w) (η : ℝ) (f : TJConf (Sites d L) → EuclideanSpace ℂ κ) (z : Sites d L)
    (hR : 0 < R) :
    0 ≤ recordEmpty hp hτ q K η f z := by
  unfold recordEmpty
  refine div_nonneg (Finset.sum_nonneg fun u _ => integral_nonneg fun σ => ?_) (Nat.cast_nonneg _)
  refine mul_nonneg (((partReadCells hp u).setup hτ (JointState.coordAmp f)).fullWeight_nonneg σ) ?_
  unfold Cells.rawEmptyVolume
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · unfold vol
    positivity
  · exact le_rfl

def shellCap (d : Dim) := activeCellsConst d * 12

lemma shellPositive : 0 < (shellCap d) := mul_pos (activeCellsConst_pos _) (by norm_num)

lemma empty_cap (hp : ValidCellParams L m l) (K : Cells d L R w)
    (hτ : 0 < τ) (η' : ℝ) (hu : nsq f = 1) (z : Sites d L)
    (hq : 2 ≤ q) (hL : 2*q < L) (hR : 2 ≤ R) (hw : 1 ≤ w) (h6 : 6*w*R ≤ q)
    (hlaw : SurfaceLaw d R w 12 q O
      (placement m l (quarticIsBoundedShiftLaw d.toNat hq) O))
    (a : Sample d L q m l)
    (ha : 0 < (draw L m l (quarticIsBoundedShiftLaw d.toNat hq)).weight a) :
    empty hp K O τ η' hu z a ≤ (shellCap d) * ((q:ℝ)/R)^(d.toNat-1) := by
  let I := inside O a
  have hi : 0 < (placement m l (quarticIsBoundedShiftLaw d.toNat hq) O).weight I :=
    (Law.weight_map_pos_iff (draw L m l (quarticIsBoundedShiftLaw d.toNat hq))
      (inside O) I).mpr ⟨a,ha,rfl⟩
  have ht := card_activeCells_cube_le (by omega : 1 ≤ q) (by omega) hL hR hw h6 K
    (hlaw.1 I hi).2.2.1 z
  have hw' := zero_lt_one.trans_le hw
  let H := (shellCap d) * ((q:ℝ)/R)^(d.toNat-1)
  have hH : 0 ≤ H := mul_nonneg shellPositive.le (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by linarith)) _)
  unfold empty
  dsimp only
  split
  · rename_i h
    let r := primary hp O a τ hu h
    let ν := readMeasure I τ (boxes O a) ↥(boxes O a)
    have hs (p : Pair d L) : emptySample K η' q I p z ≤ H := by
      unfold emptySample
      have hsub := (Finset.filter_subset (fun y => p.eEmpty η' Iᶜ (K.large y))
        (cubeEmptyShellCells K q I z)).trans (cubeEmptyShellCells_subset_cubeActiveCells hw K q I z)
      have hd := (Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hsub)).trans ht
      refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
      change w^(d.toNat-1) * ((shellCap d) * (((q:ℝ)/R)/w)^(d.toNat-1)) = (shellCap d) * ((q:ℝ)/R)^(d.toNat-1)
      rw [div_pow];field_simp
    change (∫ ω, r.mass ω * emptySample K η' q I (r.pair ω) z ∂ν) ≤ H
    obtain ⟨hin,hunit⟩ := r.normal hτ
    refine (integral_mono_of_nonneg
      (Eventually.of_forall fun ω => mul_nonneg (nsqSide_nonneg (r.f ω))
        (emptySample_nonneg hw'.le K η' q I (r.pair ω) z)) (hin.mul_const H)
      (Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left (hs (r.pair ω))
        (nsqSide_nonneg (r.f ω)))).trans_eq ?_
    rw [integral_mul_const,hunit,one_mul]
  · exact hH


def emptyRate (d : Dim) : ℝ := 2 * (8:ℝ)^d.toNat * 90
def badRate (d : Dim) (w η : ℝ) := 90 * w * cellsTypesConst d w (2*η)

abbrev law (d : Dim) (L : ℕ) [NeZero L] (hq : 2 ≤ q) (m l : ℕ) :=
  draw L m l (quarticIsBoundedShiftLaw d.toNat hq)

set_option maxHeartbeats 800000 in
/-- The factor w in the probability of meeting a cell cancels the ratio
of a shell charge to cell volume. Only the bad-cell coefficients depend on w. -/
theorem shell_means (hp : ValidCellParams L m l) (D : Grid d L q)
    (K : Cells d L R w) (hq : 2 ≤ q) (hw : 1 ≤ w) (hR : 2 ≤ R)
    (hL : 2*q < L) (h40 : 40*w*R ≤ q) (hlR : (l:ℝ) ≤ R)
    {S : Region d L} (hS : S ⊆ corners d L q)
    (hτ : 0 < τ) (he : 0 < η') (he' : 2*η' < rhoStarConst d)
    (hη : 0 < η) (hη' : 2*η ≤ cellsEta0 d w η')
    (hu : nsq f = 1) (hz : z ∈ corners d L q) :
    let O := S.biUnion (cube q)
    let s := (q:ℝ)/R
    let β := recordBeta hp hτ q K η f z
    let v := recordEmpty hp hτ q K η f z
    let π := law d L hq m l
    π.mean (bad hp K O τ η' hu z) ≤ badRate d w η/s * β ∧
    π.mean (empty hp K O τ η' hu z) ≤ (emptyRate d)/s * v + w^(d.toNat-1)*badRate d w η/s * β ∧
    ∀ i, 0 < π.weight i → empty hp K O τ η' hu z i ≤ (shellCap d) * s^(d.toNat-1) := by
  intro O s β v π
  have hw' := zero_lt_one.trans_le hw
  have hr : 0 < R := by linarith
  have hwr : R ≤ w*R := le_mul_of_one_le_left hr.le hw
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr (by omega)) hr
  have h6 : 6*w*R ≤ q := by linarith only [hwr,h40,hr]
  have h80 : 80*w*R ≤ L := by
    linarith only [h40,show (2:ℝ)*q < L by exact_mod_cast hL]
  have hlq : 8*l ≤ q := by
    have : (8:ℝ)*l ≤ q := by linarith only [hwr,h40,hr,hlR]
    exact_mod_cast this
  have hcol : 10*w*R + 6*(l:ℝ) ≤ q := by linarith only [hwr,h40,hr,hlR]
  have hsurf := (placement_quartic_cornerCubeUnion_surfaceLaw hp D.divides hlq hcol hS).1
  have h := placement_estimate hp D K hw (by linarith) h80 h40 hS
    (quarticIsBoundedShiftLaw d.toNat hq) hsurf hτ he he' hη hη' hu hz
  let P := (d.toNat : ℝ)*2*(11*w+4*(l:ℝ)/R)
  have hP : P ≤ 90*w := by
    have hh : 4*(l:ℝ)/R ≤ 4 := (div_le_iff₀ hr).mpr (by linarith)
    unfold P
    cases d <;> norm_num [Dim.toNat] <;> linarith
  have hpw : P/w ≤ 90 := (div_le_iff₀ hw').mpr hP
  have hβ : 0 ≤ β := recordBeta_nonneg ..
  have hv : 0 ≤ v := smooth_empty_nonneg hp hτ q K η f z hr
  have hk : P*cellsTypesConst d w (2*η) ≤ badRate d w η :=
    mul_le_mul_of_nonneg_right hP (cellsTypesConst_pos d hw'.le (by positivity)).le
  refine ⟨h.1.trans ?_,h.2.trans ?_,empty_cap hp K hτ η' hu z hq hL hR hw h6 hsurf⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hs.le) hβ
  · refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hs.le) hv
      exact mul_le_mul_of_nonneg_left hpw (by positivity : 0 ≤ 2*(8:ℝ)^d.toNat)
    · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hs.le) hβ
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (pow_nonneg hw'.le _)


end Marginal.Cube

end FixedU
