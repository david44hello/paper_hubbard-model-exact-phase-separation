-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefShift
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

lemma uniform_bound {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (π : Law X) {F : X × Y → ℝ} {G : Y → ℝ}
    (h : ∀ y, π.mean (fun x => F (x,y)) ≤ G y) :
    (π.withUniform Y).mean F ≤ (∑ y, G y) / (Fintype.card Y:ℝ) := by
  rw [Law.mean_withUniform]
  simp only [div_eq_inv_mul]
  rw [Law.mean_scale, Law.mean_sum _ Finset.univ (fun y x => F (x,y))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => h y) (by positivity)

/-- The complete observables use the very partition used to obtain the
exterior. Averaging in this order keeps the factor 1/w on the empty term. -/
theorem placement (hq : 2 ≤ q) (D : Grid d L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners d L q) (hz : z ∈ corners d L q)
    (K : Cells d L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst d)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 d w η')
    (hg : nsq g = 1) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let s := (q:ℝ)/R
    let π := (law d hq).withUniform (Part d L m l)
    ∀ hi : ∀ a : Sample d L q m l, (region T O a).Nonempty,
      π.mean (read hp T O τ hg hi (bad K η' q z)) ≤
        badScale d w η / s * recordBeta hp hτ q K η g z ∧
      π.mean (read hp T O τ hg hi (empty K η' q z)) ≤
        (emptyScale d) / s * recordEmpty hp hτ q K η g z +
          w^(d.toNat-1) * badScale d w η / s * recordBeta hp hτ q K η g z := by
  intro O T s π hi
  have h (u : Part d L m l) := mean_shift hq D hp hS hz K hw hR hl hs hτ ha hb hc he hg u hi
  constructor
  · refine (uniform_bound (law d hq) (fun u => (h u).1)).trans_eq ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    rfl
  · refine (uniform_bound (law d hq) (fun u => (h u).2)).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div,
      mul_div_assoc, mul_div_assoc]
    rfl

abbrev Family (d : Dim) (L k : ℕ) := Sites d L → TJConf (Sites d L) → EuclideanSpace ℂ (Fin k)
variable {G : Family d L k}

/-- Lift a side observable to the joint draw and translated reference.
The shift and the second partition select the surface and all the readings. -/
def joint (hp : ValidCellParams L m l) (T : ℕ) (O : Region d L) (τ : ℝ)
    (hg : ∀ t, nsq (G t) = 1) (hj : ∀ a : Draw d L q m l, (right T O a).Nonempty)
    (F : Region d L → Pair d L → ℝ) (a : Draw d L q m l) (t : Sites d L) :=
  let B := ExteriorBoxes.snapped hp (outerSet T O) (shiftToSite a.1.1) a.2 (hj a)
  let r := B.side τ (hg t)
  ∫ ω, r.mass ω * F (right T O a) (r.pair ω) ∂readMeasure (right T O a) τ B.family ↥B.family

lemma nonempty_sample (hj : ∀ a : Draw d L q m l, (right T O a).Nonempty)
    (a : Sample d L q m l) : (region T O a).Nonempty := hj ((a.1,a.2),a.2)

lemma avg_joint (hq : 2 ≤ q) (hp : ValidCellParams L m l) (τ : ℝ)
    (hg : ∀ t, nsq (G t) = 1) (hj : ∀ a : Draw d L q m l, (right T O a).Nonempty)
    (F : Region d L → Pair d L → ℝ) :
    avg hq (joint hp T O τ hg hj F) = (Outside.unifSiteLaw d L).mean fun t =>
      ((law d hq).withUniform (Part d L m l)).mean
        (read hp T O τ (hg t) (nonempty_sample hj) F) :=
  SecondCrude.avg_sample hq (fun a t => read hp T O τ (hg t) (nonempty_sample hj) F a)

theorem translated (hq : 2 ≤ q) (D : Grid d L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners d L q) (hz : z ∈ corners d L q)
    (K : Cells d L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst d)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 d w η')
    (hg : ∀ t, nsq (G t) = 1) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let s := (q:ℝ)/R
    let ν := Outside.unifSiteLaw d L
    ∀ hj : ∀ a : Draw d L q m l, (right T O a).Nonempty,
      avg hq (joint hp T O τ hg hj (bad K η' q z)) ≤
        badScale d w η / s * ν.mean (fun t => recordBeta hp hτ q K η (G t) z) ∧
      avg hq (joint hp T O τ hg hj (empty K η' q z)) ≤
        (emptyScale d) / s * ν.mean (fun t => recordEmpty hp hτ q K η (G t) z) +
          w^(d.toNat-1) * badScale d w η / s * ν.mean (fun t => recordBeta hp hτ q K η (G t) z) := by
  intro O T s ν hj
  have ht (t : Sites d L) := placement hq D hp hS hz K hw hR hl hs hτ ha hb hc he
    (hg t) (nonempty_sample hj)
  rw [avg_joint, avg_joint, ← ν.mean_scale, ← ν.mean_scale, ← ν.mean_scale, ← ν.mean_add]
  exact ⟨ν.mean_le fun t _ => (ht t).1,ν.mean_le fun t _ => (ht t).2⟩

end Marginal.RefCells

end FixedU
