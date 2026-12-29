-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefPlacement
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
  {K : Cells d L R w} {S O : Region d L} {g : TJConf (Sites d L) → EuclideanSpace ℂ (Fin k)} {z : Sites d L} {G : Family d L k}

/-- Section 7 uses the volume of the actual enlarged cube, including
periodic grids on which the neighborhood wraps around. -/
def fraction (R : ℝ) (q : ℕ) (z : Sites d L) (F : Sites d L → ℝ) :=
  (Outside.unifSiteLaw d L).mean fun t => F t / vol d R (enlarged d L q z)

def badFraction (hp : ValidCellParams L m l) (hτ : 0 < τ) (q : ℕ)
    (K : Cells d L R w) (η : ℝ) (G : Family d L k) (z : Sites d L) :=
  fraction R q z fun t => recordBeta hp hτ q K η (G t) z

def emptyFraction (hp : ValidCellParams L m l) (hτ : 0 < τ) (q : ℕ)
    (K : Cells d L R w) (η : ℝ) (G : Family d L k) (z : Sites d L) :=
  fraction R q z fun t => recordEmpty hp hτ q K η (G t) z

lemma empty_nonneg (hp : ValidCellParams L m l) (hτ : 0 < τ)
    (q : ℕ) (K : Cells d L R w) (η : ℝ) (g : TJConf (Sites d L) → EuclideanSpace ℂ (Fin k)) (z : Sites d L) (hr : 0 < R) :
    0 ≤ recordEmpty hp hτ q K η g z := by
  refine div_nonneg (Finset.sum_nonneg fun u _ => integral_nonneg fun σ =>
    mul_nonneg ((setup hp hτ g u).fullWeight_nonneg σ) ?_) (Nat.cast_nonneg _)
  unfold Cells.rawEmptyVolume
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · unfold vol
    positivity
  · exact le_rfl

lemma volume (D : Grid d L q) (hz : z ∈ corners d L q) (hr : 0 < R) :
    0 < vol d R (enlarged d L q z) ∧
      vol d R (enlarged d L q z) ≤ 3^d.toNat * ((q:ℝ)/R)^d.toNat := by
  constructor
  · have hn : (enlarged d L q z).Nonempty :=
      ⟨z, Outside.cube_subset_enlarged hz (Whitney.self_mem_cube D.positive z)⟩
    exact div_pos (Nat.cast_pos.mpr hn.card_pos) (by positivity)
  · rw [Absorb.enlarged_eq_nearCube_one D.positive D.divides hz]
    simpa using
      vol_nearCube hr (Nat.le_of_dvd (NeZero.pos L) D.divides) 1 z

lemma normalize (D : Grid d L q) (hz : z ∈ corners d L q) (hr : 0 < R)
    {C : ℝ} (hC : 0 ≤ C) {F : Sites d L → ℝ} (hF : ∀ t, 0 ≤ F t) :
    C / ((q:ℝ)/R) * (Outside.unifSiteLaw d L).mean F ≤
      (3^d.toNat*C) * fraction R q z F * ((q:ℝ)/R)^(d.toNat-1) := by
  obtain ⟨hv,hv'⟩ := volume D hz hr
  let s := (q:ℝ)/R
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) hr
  have hn : 0 ≤ fraction R q z F := Finset.sum_nonneg fun t _ =>
    mul_nonneg ((Outside.unifSiteLaw d L).nonnegative t) (div_nonneg (hF t) hv.le)
  have h : (Outside.unifSiteLaw d L).mean F =
      vol d R (enlarged d L q z) * fraction R q z F := by
    rw [fraction, ← Law.mean_scale]
    simp only [mul_div_cancel₀ _ hv.ne']
  rw [h]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv' hn)
    (div_nonneg hC hs.le)).trans_eq ?_
  change C / s * (3^d.toNat * s^d.toNat * _) = _ * s^(d.toNat-1)
  cases d <;> norm_num [Dim.toNat] <;> field_simp

/-- Both unweighted sample costs. The coefficient of the normalized
empty fraction is absolute. The other two coefficients may depend on w. -/
theorem fractions (hq : 2 ≤ q) (D : Grid d L q) (hp : ValidCellParams L m l)
    (hS : S ⊆ corners d L q) (hz : z ∈ corners d L q)
    (K : Cells d L R w) (hw : 4 ≤ w) (hR : 1 ≤ R) (hl : (l:ℝ) ≤ R)
    (hs : 1000*w ≤ (q:ℝ)/R) (hτ : 0 < τ)
    (ha : 0 < η') (hb : 2*η' < rhoStarConst d)
    (hc : 0 < η) (he : 2*η ≤ cellsEta0 d w η')
    (hg : ∀ t, nsq (G t) = 1) :
    let O := S.biUnion (cube q)
    let T := gap R w
    let s := (q:ℝ)/R
    let νb := badFraction hp hτ q K η G z
    let νe := emptyFraction hp hτ q K η G z
    ∀ hj : ∀ a : Draw d L q m l, (right T O a).Nonempty,
      avg hq (joint hp T O τ hg hj (bad K η' q z)) ≤
        (3^d.toNat * badScale d w η) * νb * s^(d.toNat-1) ∧
      avg hq (joint hp T O τ hg hj (empty K η' q z)) ≤
        (3^d.toNat * (emptyScale d)) * νe * s^(d.toNat-1) + (3^d.toNat * (w^(d.toNat-1) * badScale d w η)) * νb * s^(d.toNat-1) := by
  intro O T s νb νe hj
  have hr := zero_lt_one.trans_le hR
  have hn := badScale_nn (d := d) (by linarith : 0 ≤ w) hc
  have hn' : 0 ≤ (emptyScale d) := by unfold emptyScale; positivity
  obtain ⟨hB,hV⟩ := translated hq D hp hS hz K hw hR hl hs hτ ha hb hc he hg hj
  have hβ (t) := recordBeta_nonneg hp hτ q K η (G t) z
  have hE (t) := empty_nonneg hp hτ q K η (G t) z hr
  exact ⟨hB.trans (normalize D hz hr hn hβ),hV.trans (add_le_add
    (normalize D hz hr hn' hE) (normalize D hz hr (mul_nonneg (pow_nonneg (by linarith : 0 ≤ w) (d.toNat-1)) hn) hβ))⟩

end Marginal.RefCells

end FixedU
