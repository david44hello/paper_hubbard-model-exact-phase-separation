-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReferenceControl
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

open FixedU.Marginal Join Restore
variable {d : Dim} {L n : ℕ} [NeZero L] {U C₀ a₀ p m ε B ξ : ℝ} {Z : Interaction d}
    {r : Recorded d L n} {f : Ensemble d L} {g : TJConf (V d L) → ℝ}
open FixedU.Spin
variable {t : V d L} {u : Occupation d L → ℝ}

theorem pull_count (hu : shiftSigns (d := d) t u) (r : Recorded d L n) :
    (projectedEnsemble (movedRecord r hu)).avg (localVacancies Finset.univ) =
    (projectedEnsemble r).avg (localVacancies Finset.univ) := by
  simp only [localVacancies,avg_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t)
    (fun x => (projectedEnsemble r).avg (emptyOp x)))
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    (carry_empty hu x).eval hu (r.ψ i)

theorem pull_links (hu : shiftSigns (d := d) t u) (r : Recorded d L n) (U : ℝ) :
    (∑ x, ∑ y, link (projectedEnsemble (movedRecord r hu)) U x y) =
      ∑ x, ∑ y, link (projectedEnsemble r) U x y := by
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t)
    (fun x => ∑ y, link (projectedEnsemble r) U x y))
  refine Finset.sum_congr rfl fun x _ => Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft t)
    (fun y => link (projectedEnsemble r) U (t+x) y))
  refine Finset.sum_congr rfl fun y _ => ?_
  have ht : (torusGraph d.toNat L).Adj (t+x) (t+y) ↔ (torusGraph d.toNat L).Adj x y := by
    simp [torusGraph,add_assoc]
  change link _ _ x y = link _ _ (t+x) (t+y)
  simp only [link,ht]
  split
  · exact congrArg (polaronR d U ^ 2 / 2 * ·) (Finset.sum_congr rfl fun i _ =>
      (carry_bond hu U x y).eval hu (r.ψ i))
  rfl

theorem pull_energy (hL : 4 ≤ L) (hp : 0 < U) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : shiftSigns (d := d) t u) (r : Recorded d L n) (m : ℝ) :
    surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (movedRecord r hu).ψ) =
      surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g r.ψ) := by
  change surfaceEnergy d _ _ _ (projectedFamily (movedRecord r hu) g) =
    surfaceEnergy d _ _ _ (projectedFamily r g)
  rw [recorded_surface hL hp hg,recorded_surface hL hp hg,pull_links,pull_count]

theorem count_measured (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (r : Recorded d L n) :
    occupation d Finset.univ (amplitudes g r.ψ) =
      (projectedEnsemble r).avg (localVacancies Finset.univ) := by
  rw [← occupation_register]
  exact Finset.sum_congr rfl fun i _ => (occupation_gauge _ (r.projected i) hg.sq_one).symm

end ExactHubbard.Coherent
