-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GapRead
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open WeakExchange.Outside
variable (f : TJConf (Sites d L) → EuclideanSpace ℂ ι)

lemma weight_occupation (u : Sites d L → ℝ) :
    ∑ i, weightedOccupation u (coord f i) = weightedOccupation u f := by
  simp only [weightedOccupation_eq_blockCount]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  rfl

lemma weight_kinetic (R : ℝ) (u : Sites d L → ℝ) :
    ∑ i, weightedKinetic d R u (coord f i) = weightedKinetic d R u f := by
  unfold weightedKinetic
  rw [← Finset.mul_sum,Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold weightedOrdCost
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η e.1 = none
  · by_cases hy : η e.2 = none <;> simp only [hx,hy,ite_false,ite_true,← Finset.mul_sum]
    · rw [PiLp.norm_sq_eq_of_L2 (x := f η)]; rfl
    · rw [PiLp.norm_sq_eq_of_L2 (x := u e.2 • f (swapAt e.1 e.2 η) -
        (u e.1 * holeSign (stdSign _) e.1 e.2 η) • f η)]; rfl
  simp [hx]

open Join Restore
lemma site_weight_zero {n : ℕ} {g : TJConf (V d L) → ℝ} {r : Recorded d L n}
    {φ : Ensemble d L} (hr : φ.RecordedBy r) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {x : V d L} (hx : φ.avg (emptyOp x) = 0) (i) :
    Exclusion.siteWt ((numbered r).waves g i) x = 0 := by
  have he := (vacancy_register hr hg x).trans hx
  refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp he i (Finset.mem_univ i)
  exact fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

end ExactHubbard.Coherent
