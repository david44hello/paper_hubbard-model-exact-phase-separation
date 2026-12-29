-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CrudeGradLongDefs
public import FixedU.CrudeGradLongCellClose
public import FixedU.CrudeGradLongCellMarksMean
public import WeakExchange.CloseWeightBond
import Mathlib

/-!
# The marked sites for the amplitudes with a cut-off (`CrudeGradLongCellCut`)

`nearHole` of `marks_fam` for the family `cutSector χ f`, from `close_cut`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L]

open Classical in
lemma sum_close_amp_eq_closeHoleWt (m : ℕ) (g : TJConf (Sites .d2 L) → ℂ)
    (x : Sites .d2 L) :
    ∑ Y : Region .d2 L,
        (if ∃ z ∈ Y, Body.Near m x z then sqn (amp (stdSign _).sgn (holeVec g) Y x) else 0) =
      Crude.closeHoleWt .d2 m x g := by
  let C : Finset (Sites .d2 L) → Prop :=
    fun X => ∃ z ∈ X, z ≠ x ∧ torusMaxDist x z ≤ m
  calc
    (∑ Y : Region .d2 L,
        if ∃ z ∈ Y, Body.Near m x z then sqn (amp (stdSign _).sgn (holeVec g) Y x) else 0)
      = ∑ Y : Region .d2 L, if x ∈ Y then 0 else
          (if C (insert x Y) then sqn (holeVec g (insert x Y)) else 0) := by
      refine Finset.sum_congr rfl fun Y _ => ?_
      rw [sqn_amp]
      by_cases hx : x ∈ Y
      · simp [hx]
      · have hC : C (insert x Y) ↔ ∃ z ∈ Y, Body.Near m x z := by
          constructor
          · rintro ⟨z, hz, hne, hd⟩
            exact ⟨z, Finset.mem_of_mem_insert_of_ne hz hne,
              (Wall.near_iff_torusMaxDist_le m x z).mpr hd⟩
          · rintro ⟨z, hz, hnear⟩
            exact ⟨z, Finset.mem_insert_of_mem hz, fun he => hx (he ▸ hz),
              (Wall.near_iff_torusMaxDist_le m x z).mp hnear⟩
        simp only [hx, ↓reduceIte, hC]
    _ = Crude.closeHoleWt .d2 m x g := by
      rw [sum_insert_flip x (fun X => if C X then sqn (holeVec g X) else 0)]
      simp_rw [← ite_and]
      rw [sum_sets g (fun X => x ∈ X ∧ C X)]
      simp only [Crude.closeHoleWt, C, Exclusion.mem_holes]

lemma sqn_cut (χ : Sites .d2 L → ℝ) (f : Statements2D.ComplexWave .d2 L) (Y : Region .d2 L) (x : Sites .d2 L) :
    sqn (cutSector χ f Y x) =
      χ x ^ 2 * sqn (amp (stdSign _).sgn (holeVec f) Y x) := by
  unfold cutSector CrudeApply.sector sqn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]


lemma close_site (l : ℕ) (χ : Sites .d2 L → ℝ) (f : Statements2D.ComplexWave .d2 L) (x : Sites .d2 L) :
    (∑ Y : Region .d2 L, @ite ℝ (∃ z ∈ Y, Body.Near (4 * l) x z) (Classical.propDecidable _)
      (sqn (cutSector χ f Y x)) 0) = χ x ^ 2 * Crude.closeHoleWt .d2 (4 * l) x f := by
  rw [← sum_close_amp_eq_closeHoleWt (4 * l) f x,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  by_cases h : ∃ z ∈ Y, Body.Near (4 * l) x z
  · rw [ite_eq_left h, ite_eq_left h]
    exact sqn_cut χ f Y x
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- The close holes of the family with the cut-off. -/
theorem nearHole_cut (l : ℕ) (χ : Sites .d2 L → ℝ) (f : Statements2D.ComplexWave .d2 L) :
    Large31.nearHole l (fun Y => cutSector χ f Y) =
      ∑ x, χ x ^ 2 * Crude.closeHoleWt .d2 (4 * l) x f := by
  unfold Large31.nearHole
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => close_site l χ f x

/-- **The close holes with a cut-off are paid by the kinetic energy.** -/
theorem nearHole_cut_le {l : ℕ} (hl : 1 ≤ l) (hL : 8 * l + 1 ≤ L) {χ : Sites .d2 L → ℝ}
    (hχ : ∀ x, 0 ≤ χ x) {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y, |χ x - χ y| ≤ K * (torusMaxDist x y : ℝ))
    {A : Region .d2 L} (hA : ∀ x, χ x ≠ 0 → x ∈ A) (f : Statements2D.ComplexWave .d2 L) :
    Large31.nearHole l (fun Y => cutSector χ f Y) ≤
      85536 * Crude.twoHoleLocalConst .d2 * (l : ℝ) ^ 2 *
        ∑ e ∈ bonds .d2 L (thicken .d2 (20 * (l : ℝ)) A),
          (χ e.1 ^ 2 + (4 * l * K) ^ 2) * ordCost (stdSign _) e.1 e.2 f := by
  rw [nearHole_cut]
  refine (close_cut (b := 4 * l) (by omega) (by omega) hχ hK hlip hA f).trans (le_of_eq ?_)
  have h1 : ((4 * l : ℕ) : ℝ) = 4 * (l : ℝ) := by push_cast; ring
  rw [h1, show 5 * (4 * (l : ℝ)) = 20 * (l : ℝ) by ring]
  ring

end SquareTJ.CrudeGrad
