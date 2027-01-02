-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefFractions
public import WeakExchange.FullChargeBudget
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open WeakExchange.Geometry CellSurface ReadingMatch HotCubes GlueAverage

open scoped Classical
open JointState SecondCrude.BV
namespace Marginal.RefCells
variable {d : Dim} {L q m l T k : ℕ} [NeZero L] {R w τ η η' A ς ζ : ℝ}
  {K : Cells d L R w} {S O : Region d L} {g : TJConf (Sites d L) → EuclideanSpace ℂ (Fin k)} {z : Sites d L}

/-- Average the translated fractions over precisely the cubes that are
charged. This definition also gives zero when there are no surface cubes. -/
def surfaceMean (q : ℕ) (O : Region d L) (F : Sites d L → ℝ) : ℝ :=
  (∑ z ∈ surfaceCubes d q O, F z) / (surfaceCubes d q O).card

lemma surfaceMean_le {F : Sites d L → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ surfaceCubes d q O, F z ≤ c) : surfaceMean q O F ≤ c := by
  by_cases he : surfaceCubes d q O = ∅
  · simpa [surfaceMean, he] using hc
  have hn : (0:ℝ) < (surfaceCubes d q O).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  refine (div_le_iff₀ hn).mpr ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma price_sum (O : Region d L) (q : ℕ) (R w a Ce Cb : ℝ) (E B : Sites d L → ℝ) :
    (∑ z ∈ surfaceCubes d q O,
      (a/w + Ce*E z + Cb*B z) * ((q:ℝ)/R)^(d.toNat-1)) =
      secondPrice q R w a Ce Cb (surfaceMean q O E) (surfaceMean q O B) O := by
  by_cases he : surfaceCubes d q O = ∅
  · simp [secondPrice, area, he]
  have hn : (0:ℝ) < (surfaceCubes d q O).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  unfold secondPrice area surfaceMean
  rw [← mul_assoc]
  refine congrArg (· * ((q:ℝ)/R)^(d.toNat-1)) ?_
  field_simp

lemma avg_sum (hq : 2 ≤ q) (Y : Region d L)
    (F : Sites d L → Draw d L q m l → Sites d L → ℝ) :
    avg hq (fun a t => ∑ z ∈ Y, F z a t) = ∑ z ∈ Y, avg hq (F z) := by
  unfold avg
  simp only [Law.mean_sum _ Y (fun z t => F z _ t)]
  exact Law.mean_sum _ Y (fun z a => (Outside.unifSiteLaw d L).mean (F z a))

variable {G : Family d L k}
def emptyRate (d : Dim) (A : ℝ) := FullKeepMany.shellFactor d A * (3^d.toNat * emptyScale d)

/-- All terms multiplying the translated bad fraction, including the
bad cells adjacent to full ones. -/
def fullBadRate (d : Dim) (w η ς ζ A : ℝ) :=
  FullCharge.totalBadFactor d w ς ζ A * (3^d.toNat * badScale d w η) +
    FullKeepMany.shellFactor d A * (3^d.toNat * (w^(d.toNat-1) * badScale d w η))

lemma fullBadRate_nn (hw : 0 < w) (hη : 0 < η) (hA : 0 ≤ A) (ς ζ : ℝ) :
    0 ≤ fullBadRate d w η ς ζ A := by
  have := FullCharge.totalBadFactor_pos d hw hA ς ζ
  have := FullKeepMany.shellFactor_pos hA d
  have := badScale_nn (d := d) hw.le hη
  unfold fullBadRate
  positivity

/-- The right side of the measured construction at the given grid K.
Both the reference and its box partition are the ones in the trial. -/
def fullPrice (hp : ValidCellParams L m l) (K : Cells d L R w) (O : Region d L)
    (τ η' ς ζ A : ℝ) (hg : ∀ t, nsq (G t) = 1)
    (hj : ∀ a : Draw d L q m l, (right (gap R w) O a).Nonempty)
    (z : Sites d L) (a : Draw d L q m l) (t : Sites d L) :=
  let B := ExteriorBoxes.snapped hp (outerSet (gap R w) O) (shiftToSite a.1.1) a.2 (hj a)
  let r := B.side τ (hg t)
  FullCharge.cubePrice r K q η' ς ζ A z

lemma avg_fullPrice (hq : 2 ≤ q) (hp : ValidCellParams L m l) (K : Cells d L R w)
    (τ η' ς ζ A : ℝ) (hg : ∀ t, nsq (G t) = 1)
    (hj : ∀ a : Draw d L q m l, (right (gap R w) O a).Nonempty) (z : Sites d L) :
    avg hq (fullPrice hp K O τ η' ς ζ A hg hj z) =
      FullCharge.totalAreaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1) +
      FullKeepMany.shellFactor d A * avg hq (joint hp (gap R w) O τ hg hj (empty K η' q z)) +
      FullCharge.totalBadFactor d w ς ζ A *
        avg hq (joint hp (gap R w) O τ hg hj (bad K η' q z)) := by
  have he : fullPrice hp K O τ η' ς ζ A hg hj z = fun a t =>
      FullCharge.totalAreaFactor d A / w * ((q:ℝ)/R)^(d.toNat-1) +
      FullKeepMany.shellFactor d A * joint hp (gap R w) O τ hg hj (empty K η' q z) a t +
      FullCharge.totalBadFactor d w ς ζ A * joint hp (gap R w) O τ hg hj (bad K η' q z) a t :=
    rfl
  rw [he]
  simp only [avg, Law.mean_add, Law.mean_scale, Law.mean_const]

/-- Per-cube price with the full and non-full coefficients. The two
fractions are the means over translations for this specific cube. -/
theorem mean_cubePrice (hq : 2 ≤ q) (D : Grid d L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners d L q) (hz : z ∈ corners d L q)
    (K : Cells d L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst d)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 d w η')
    (hg : ∀ t, nsq (G t) = 1) (hA : 0 ≤ A) (ς ζ : ℝ) :
    let O := S.biUnion (cube q)
    let νb := badFraction hp hτ q K η G z
    let νe := emptyFraction hp hτ q K η G z
    ∀ hj : ∀ a : Draw d L q m l, (right (gap R w) O a).Nonempty,
      avg hq (fullPrice hp K O τ η' ς ζ A hg hj z) ≤
        (FullCharge.totalAreaFactor d A / w + emptyRate d A * νe +
          fullBadRate d w η ς ζ A * νb) * ((q:ℝ)/R)^(d.toNat-1) := by
  intro O νb νe hj
  obtain ⟨hB,hV⟩ := fractions hq D hp hS hz K hw hR hl hs hτ ha hb hc he hg hj
  rw [avg_fullPrice]
  have hb' := (FullCharge.totalBadFactor_pos d (by linarith : 0 < w) hA ς ζ).le
  have he' := (FullKeepMany.shellFactor_pos hA d).le
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hV he'))
    (mul_le_mul_of_nonneg_left hB hb')).trans_eq ?_
  unfold fullBadRate emptyRate νb νe
  ring

/-- Section 14.3 surface sum of the `FullCharge.cubePrice` term in
`mean_integral_cost_le`. The strip is accounted for separately. -/
theorem mean_cubePrice_sum (hq : 2 ≤ q) (D : Grid d L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners d L q)
    (K : Cells d L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst d)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 d w η')
    (hg : ∀ t, nsq (G t) = 1) (hA : 0 ≤ A) (ς ζ : ℝ) :
    let O := S.biUnion (cube q)
    let νb := surfaceMean q O (badFraction hp hτ q K η G)
    let νe := surfaceMean q O (emptyFraction hp hτ q K η G)
    ∀ hj : ∀ a : Draw d L q m l, (right (gap R w) O a).Nonempty,
      avg hq (fun a t =>
        let B := ExteriorBoxes.snapped hp (outerSet (gap R w) O) (shiftToSite a.1.1) a.2 (hj a)
        let r := B.side τ (hg t)
        ∑ z ∈ surfaceCubes d q O, FullCharge.cubePrice r K q η' ς ζ A z) ≤
      secondPrice q R w (FullCharge.totalAreaFactor d A) (emptyRate d A)
        (fullBadRate d w η ς ζ A) νe νb O := by
  intro O νb νe hj
  refine (avg_sum hq (surfaceCubes d q O) (fullPrice hp K O τ η' ς ζ A hg hj)).trans_le ?_
  refine le_trans ?_ (price_sum O q R w (FullCharge.totalAreaFactor d A)
    (emptyRate d A) (fullBadRate d w η ς ζ A) (emptyFraction hp hτ q K η G)
      (badFraction hp hτ q K η G)).le
  exact Finset.sum_le_sum fun z hz => mean_cubePrice hq D hp hS (Finset.mem_filter.mp hz).1 K
    hw hR hl hs hτ ha hb hc he hg hA ς ζ hj

end Marginal.RefCells

end FixedU
