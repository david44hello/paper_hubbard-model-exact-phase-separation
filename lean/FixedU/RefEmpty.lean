-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RefTrace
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

variable {b J : ℝ}

variable {G : Family d L k}

lemma mul_fraction (hr : 0 < vol d R (enlarged d L q z)) (F : Sites d L → ℝ) :
    vol d R (enlarged d L q z) * fraction R q z F =
      (Outside.unifSiteLaw d L).mean F := by
  rw [fraction, ← Law.mean_scale]
  simp only [mul_div_cancel₀ _ hr.ne']

/-- Translation makes the mean occupancy density on each enlarged cube
equal to the global density. This step does not require any invariance
of the measured labels. -/
theorem fraction_account (D : Grid d L q) (hp : ValidCellParams L m l)
    (K : Cells d L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : ∀ t, nsq (G t) = 1) {n : ℝ}
    (ho : ∀ Y : Region d L, (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (G t)) =
      vol d R Y * n)
    (hz : z ∈ corners d L q) :
    n +
      rhoStarConst d * emptyFraction hp hτ q K η G z ≤
      rhoStarConst d + 2*η + badFraction hp hτ q K η G z := by
  have hv := (volume D hz hr).1
  have h := (Outside.unifSiteLaw d L).mean_le fun t _ =>
    smooth_account D hp K hk hoff hr hw hτ hη (hg t) z
  rw [Law.mean_add, Law.mean_scale, Law.mean_add, Law.mean_const, ho] at h
  apply le_of_mul_le_mul_left _ hv
  rw [emptyFraction, badFraction, mul_add, mul_add _ (rhoStarConst d + 2*η),
    mul_left_comm _ (rhoStarConst d), mul_fraction hv, mul_fraction hv,
    mul_comm _ (rhoStarConst d + 2*η)]
  exact h


/-- Occupation fixes the empty fraction up to the measured bad fraction. -/
lemma surface_empty (D : Grid d L q) (hp : ValidCellParams L m l)
    (K : Cells d L R w) (hk : K.k ∣ q) (hoff : K.offset = 0)
    (hr : 0 < R) (hw : 8 ≤ w) (hτ : 0 < τ) (hη : 0 ≤ η)
    (hg : ∀ t, nsq (G t) = 1) {n : ℝ}
    (ho : ∀ Y : Region d L, (Outside.unifSiteLaw d L).mean (fun t => occupation d Y (G t)) =
      vol d R Y * n) (hb : 0 < b) (hηb : η ≤ b * rhoStarConst d / 2)
    (hn : (1-9*b) * rhoStarConst d ≤ n)
    (hbad : surfaceMean q O (badFraction hp hτ q K η G) ≤ b * rhoStarConst d) :
    surfaceMean q O (emptyFraction hp hτ q K η G) ≤ 11*b := by
  let Y := surfaceCubes d q O
  have hρ := Sec1.rhoStarConst_pos d
  by_cases hy : Y = ∅
  · have he : surfaceCubes d q O = ∅ := hy
    simpa [surfaceMean,he] using (show (0:ℝ) ≤ 11*b by positivity)
  have hc : (0:ℝ) < Y.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hy))
  let ρ := rhoStarConst d
  let E := emptyFraction hp hτ q K η G
  let B := badFraction hp hτ q K η G
  have he : ∀ z ∈ Y, ρ * E z ≤ 10*b*ρ + B z := by
    intro z hz
    have h := fraction_account D hp K hk hoff hr hw hτ hη hg ho (Finset.mem_filter.mp hz).1
    unfold E B ρ
    linarith only [h,hηb,hn]
  have hs := Finset.sum_le_sum he
  rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hs
  change (∑ z ∈ Y, E z) / (Y.card:ℝ) ≤ 11*b
  change (∑ z ∈ Y, B z) / (Y.card:ℝ) ≤ b*ρ at hbad
  rw [div_le_iff₀ hc] at hbad ⊢
  apply le_of_mul_le_mul_left _ (show 0 < ρ from hρ)
  linarith only [hs,hbad]

end Marginal.RefCells

end FixedU
