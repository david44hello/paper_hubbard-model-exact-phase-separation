-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftedReference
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

lemma invariant_D (W : Window) (R : ℝ) (p l q : ℕ) [NeZero p]
    {s : ℝ} (hs : s*s = 1) (f : CWave .d2 L) (Q : V .d2 L) :
    D_Q_physC p l q W R (fun x => (s:ℂ)*f x) Q = D_Q_physC p l q W R f Q := by
  unfold D_Q_physC D_chiC
  rw [weightedKinetic_smul hs]
  refine congrArg (fun t : ℝ => Outside.weightedKinetic .d2 R (chiHatQ q Q) f - t) ?_
  unfold partSingleMean2DC Law.mean
  refine Finset.sum_congr rfl fun P _ => congrArg (_ * ·) <|
    integral_congr_ae (Filter.Eventually.of_forall fun ω => by
      dsimp only
      rw [partSpinLabelWeight_smul P hs,partRawPair_smul P hs])

include ht hg in
lemma moved_excess (W : Window) (R : ℝ) (p l q : ℕ) [NeZero p] (t : Sites .d2 L) :
    Planar.excess p l q W R (fun i x => shifted hu ψ g t x i) 0 =
      Planar.excess p l q W R (translate t ψ g) 0 := by
  have h : Moves t (projectedFamily (numbered ψ) g) (shifted hu ψ g t) :=
    moves_of_numbered ht hg (hu t) _ (numbered_sectors ψ g)
  rw [← translated_excess g ψ t p l q W R,excess_split]
  refine Eq.trans ?_ (excess_split p l q W R (translatedFamily ψ g t) 0).symm
  refine congrArg (max 0) (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨c,hc,he⟩ := h i
  rw [he,invariant_D W R p l q hc]
  rfl

include ht hg in
lemma discrepancy_zero (W : Window) (h : Tests L p l q W R δ) (hd : 0 ≤ δ)
    (hr : 1 ≤ R) (hq : 4 ≤ q) (hs : 4*R ≤ (q:ℝ)) (hdiv : q ∣ L)
    (t : Sites .d2 L) :
    familyExcess p l q W R (shifted hu ψ g t) 0 ≤
      Planar.excess p l q W R (translate t ψ g) 0 +
      3*δ * Reference.load R (Absorb.fiveCube .d2 L q 0) g ((numbered ψ).shift hu t) := by
  have h0 : (0 : V .d2 L) ∈ corners .d2 L q := by simp [corners]
  have hx := h.family hd hr hs hdiv h0 (shifted hu ψ g t)
  rw [moved_excess ht hg hu ψ W R p l q t,familyFive_eq] at hx
  refine hx.trans (add_le_add le_rfl ?_)
  let Y := Absorb.fiveCube .d2 L q 0
  let f := shifted hu ψ g t
  change δ*(2*(R^2*kinetic .d2 Y f)+3*occupation .d2 Y f) ≤
    3*δ*(R^2*kinetic .d2 Y f+occupation .d2 Y f)
  linarith only [mul_nonneg hd (mul_nonneg (sq_nonneg R) (Crude.kinetic_nonneg .d2 Y f))]

end PlanarCost

end ExactHubbard.Coherent
