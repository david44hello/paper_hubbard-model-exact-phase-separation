-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExcessMean
public import ExactHubbard.WidePay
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
variable {L p l q n : ℕ} [NeZero L] [NeZero p]
    {R η τ C₂ w δ : ℝ} {K : Cells .d2 L R w} {W : Window}
open Join Restore
variable {g : TJConf (V .d2 L) → ℝ} {u : V .d2 L → Occupation .d2 L → ℝ}
  (ht : IsEvenTorusSize L) (hg : IsLocalGauge (torusGraph 2 L) g)
  (hu : ∀ t, FixedU.Spin.shiftSigns (d := .d2) t (u t)) (ψ : Recorded .d2 L n)

open FixedU.Marginal
variable {p₁ l₁ : ℕ} [NeZero p₁]

lemma ref_nonneg (K : Cells .d2 L R w) (τ η : ℝ) (p l q : ℕ) [NeZero p]
    (f : Fin n → ComplexWave .d2 L) (j : Bool) :
    0 ≤ Planar.ref p l q K τ η f j := by
  unfold Planar.ref Law.mean
  refine Finset.sum_nonneg fun t _ => mul_nonneg (Law.nonnegative _ _) (div_nonneg ?_ (sq_nonneg _))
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

lemma ref_excess_nonneg (W : Window) (R : ℝ) (p l q : ℕ) [NeZero p]
    (f : Fin n → ComplexWave .d2 L) :
    0 ≤ Planar.refExcess p l q W R f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Law.nonnegative _ _)
    (div_nonneg (le_max_left _ _) (sq_nonneg _))

include ht hg in
theorem supplied_prices {B : ℝ} (hB : 0 ≤ B)
    (W : Window) (h : Tests L p₁ l₁ q W R δ) (hd : 0 ≤ δ)
    (hr : 1 ≤ R) (hq : 4 ≤ q) (hs : 4*R ≤ (q:ℝ)) (hdiv : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L) (hp₁ : CellParams L p₁ l₁) (hl₁ : 2*l₁ ≤ L)
    (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0) (τ η : ℝ)
    (hload : Reference.load R Finset.univ g (numbered ψ) ≤ B*vol .d2 R (Finset.univ : Region .d2 L)) :
    ReferencePrices p p₁ l l₁ q W K τ η (Planar.ref p l q K τ η (ψ.waves g) true)
      (Planar.ref p l q K τ η (ψ.waves g) false)
      (Planar.refExcess p₁ l₁ q W R (ψ.waves g)+75*δ*B) (shifted hu ψ g) := by
  have H := mean_enlarged ht hg hu ψ (zero_lt_one.trans_le hr) (by omega : 0 < q)
    hdiv hp hl K hk ho τ η
  exact ⟨fun _ hi => H true hi (ref_nonneg ..),fun _ hi => H false hi (ref_nonneg ..),
    supplied_excess ht hg hu ψ hB W h hd hr hq hs hdiv hp₁ hl₁ hload⟩

end PlanarCost

end ExactHubbard.Coherent
