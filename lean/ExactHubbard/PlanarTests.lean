-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarEnergy
public import ExactHubbard.WideInputs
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
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]
variable {p l q n : ℕ} [NeZero p] {R μ m τ δ w η b cT cp c₀ C₂ ξ : ℝ}
    {D : WeakExchange.Grid .d2 L q} {W : Window} {K : Cells .d2 L R w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

open SquareTJ.PartitionKinetic2D SquareTJ.CubeColoring2D SquareTJ.Reduction2D
open SquareTJ.OutsideCut2D

/-- Remainder bound used for the global reference and the localized comparison. -/
def Tests (L p l q : ℕ) [NeZero L] [NeZero p] (W : Window) (R e : ℝ) : Prop :=
  ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1),
    (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q:ℝ)) →
    ∀ f : CWave .d2 L,
      -e * (Outside.weightedKinetic .d2 R χ f + Outside.weightedOccupation χ f +
        ((q:ℝ)/R)⁻¹^2 * occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) f) ≤
      D_chiC p l W R χ hχ f

lemma occ_univ (A : Region .d2 L) (f : CWave .d2 L) :
    occupation .d2 A f ≤ occupation .d2 Finset.univ f := by
  unfold occupation
  refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_univ _))

lemma Tests.remainder (h : Tests L p l q W R δ) (hd : 0 ≤ δ) (hs : 1 ≤ (q:ℝ)/R)
    (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (hlip : ∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ 1810 / (q:ℝ))
    (f : CWave .d2 L) :
    -δ * (Absorb.ZCase.weightedKinetic .d2 R χ f + 2*occupation .d2 Finset.univ f) ≤
      D_chiC p l W R χ hχ f := by
  refine le_trans ?_ (h χ hχ hlip f)
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hd)
  have h₁ := weightedOccupation_le_occupation_univ χ hχ f
  have h₂ := (mul_le_of_le_one_left (Crude.occupation_nonneg .d2
    (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) f)
    (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hs)) (inv_le_one_of_one_le₀ hs) (n := 2))).trans
      (occ_univ _ f)
  change Outside.weightedOccupation χ f ≤ _ at h₁
  change _ ≤ Outside.weightedKinetic .d2 R χ f + _
  linarith only [h₁,h₂]

theorem Tests.total_lower (h : Tests L p l q W R δ) (hd : 0 ≤ δ) (hs : 1 ≤ (q:ℝ)/R)
    (f : Family (Fin n) L) :
    -δ * (R^2*kinetic .d2 Finset.univ f + 2*occupation .d2 Finset.univ f) ≤ totalD p l W R f := by
  rw [← Coherent.kinetic_register,← Coherent.occupation_register,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hr := h.remainder hd hs (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    (by intro x y _; simp only [sub_self,abs_zero]; positivity) (fun x => f x i)
  rwa [weightedKinetic_const_one] at hr

set_option maxHeartbeats 1400000 in
theorem Tests.total_positive (h : Tests L p l q W R δ) (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    (hs : 1 ≤ (q:ℝ)/R) (D : WeakExchange.Grid .d2 L q) (h14 : 14*q ≤ L)
    (hα : 0 ≤ W.α) (hα1 : W.α ≤ 1) (hst : W.stop ≤ q) (hr : 0 < R)
    (f : Family (Fin n) L) :
    let s := (q:ℝ)/R
    1/441 * (∑ z ∈ corners .d2 L q, familyExcess p l q W R f z) -
      δ * (R^2*kinetic .d2 Finset.univ f) -
      (2*δ) * occupation .d2 Finset.univ f -
      (352/s^2) * occupation .d2 Finset.univ f ≤ totalD p l W R f := by
  intro s
  unfold familyExcess totalD
  rw [Finset.sum_comm,← Coherent.kinetic_register,← Coherent.occupation_register]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let g : CWave .d2 L := fun x => f x i
  have hstep := step4_excess_gain_part_2d (p₁ := p) (l₁ := l) D h14 W hα hα1 hst hr hd hd1
    (Finset.Subset.refl (corners .d2 L q)) (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩)
    (fun _ _ _ _ => rfl) g (C_n := 2) (n_φ := occupation .d2 Finset.univ g)
    (by
      intro A hA hsep χ hχ
      refine h.remainder hd hs _ hχ ?_ g
      intro x y hxy
      simp only [one_mul]
      exact (partStep4Chi_none_lipschitz D hA hsep hxy).trans
        (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg q)))
  dsimp only at hstep
  rw [weightedKinetic_const_one,Finset.mul_sum] at hstep
  exact le_trans (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (occ_univ _ g) (by positivity : 0 ≤ 352/s^2))) hstep

end PlanarCost

end ExactHubbard.Coherent
