-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SuppliedTori
public import ExactHubbard.SurfaceCombine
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
open MeasureTheory WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexOrder
variable {L p p₁ l l₁ q n j : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R η τ C₁ Cw C₂ w δ : ℝ} {K : Cells .d2 L R w} {W : Window}

lemma charge_nonneg (K : Cells .d2 L R w) (τ η : ℝ) (p l : ℕ) [NeZero p]
    (f : Fin n → ComplexWave .d2 L) (Y : Region .d2 L) (j : Bool) :
    0 ≤ Planar.measured p l K τ η f Y j := by
  unfold Planar.measured Planar.labelMean Law.mean
  refine Finset.sum_nonneg fun P _ => mul_nonneg (Law.nonnegative _ _) ?_
  refine integral_nonneg fun ω => mul_nonneg (Finset.sum_nonneg fun _ _ =>
    partSpinLabelWeight_nonneg _ _ _) ?_
  cases j
  · simp only [Bool.false_eq_true,ite_false,Outside.untruncBadCharge]
    refine Finset.sum_nonneg fun _ _ => ?_
    split
    · exact add_nonneg zero_le_one (WeakExchange.Pair.localTrace_nonneg ..)
    exact le_rfl
  simp only [ite_true,Outside.untruncEmptyVolume]
  refine Finset.sum_nonneg fun _ _ => ?_
  split
  · unfold vol
    exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  exact le_rfl

lemma price_enlarge {A B : ℝ} (ha : C₁+1 ≤ A) (hb : Cw ≤ B) (hr : 0 < R) (hw : 0 < w)
    (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (O : Region .d2 L) (τ η C₂ : ℝ)
    (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n) (φ : Recorded .d2 L j) :
    let s := (q:ℝ)/R
    let X := surfaceCubes .d2 q O
    let Y := ψ.waves g
    let Z := φ.waves g
    price p p₁ l l₁ q W K O τ η C₁ Cw C₂ g ψ φ ≤
      (A/w+A*Planar.ref p l q K τ η Z true+B*Planar.ref p l q K τ η Z false+
        B*Planar.refExcess p₁ l₁ q W R Z)*s*(X.card:ℝ) +
        A/s * (∑ i ∈ X, Planar.measured p l K τ η Y (enlarged .d2 L q i) true) +
        B/s * (∑ i ∈ X, min (Planar.gamma p p₁ l l₁ q W K τ η C₂ Y i) (s^2)) := by
  intro s X Y Z
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hr.le
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (add_le_add (div_le_div_of_nonneg_right ha hw.le)
    (mul_le_mul_of_nonneg_right ha (ref_nonneg ..))) (mul_le_mul_of_nonneg_right hb
    (ref_nonneg ..))) (mul_le_mul_of_nonneg_right hb (ref_excess_nonneg ..))) hs)
    (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith only [ha] : C₁ ≤ A) hs) (Finset.sum_nonneg fun i _ => charge_nonneg ..)))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hs) ?_)
  refine Finset.sum_nonneg fun i _ => le_min ?_ (sq_nonneg _)
  exact add_nonneg (add_nonneg (charge_nonneg ..) (le_max_left _ _)) (le_max_left _ _)

end PlanarCost

end ExactHubbard.Coherent
