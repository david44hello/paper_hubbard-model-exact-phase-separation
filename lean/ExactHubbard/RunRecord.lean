-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StepRecord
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

open Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {A S : Region d L} {U R C₀ μ ε a₀ : ℝ}
    {Z : Interaction d} {f : Ensemble d L} {κ : Type} [Fintype κ]
    {F : TJConf (V d L) → EuclideanSpace ℂ κ}

theorem recorded_run (θ : V d L → ℝ) (xs : List (V d L))
    (hr : f.RecordedBy r) (hr' : (run θ f xs).RecordedBy r') (W : Op d L) :
    (projectedEnsemble r').avg W = (run θ (projectedEnsemble r) xs).avg W := by
  induction xs generalizing n' W with
  | nil =>
    change f.RecordedBy r' at hr'
    exact (recorded_mean hr' W).trans (recorded_mean hr W).symm
  | cons x xs ih =>
    obtain ⟨j,v,hv⟩ := Leaf.recorded_exists (run θ f xs)
    rw [run] at hr'
    rw [run,step_avg]
    change (∑ i, expect W (r'.ψ i)) = _
    rw [step_record _ _ _ hv hr']
    simp_rw [← probe_eval]
    exact ih hv (probe (d := d) x (θ x) W)

lemma double_cap (f : Ensemble d L) (x : V d L) : f.avg (doubleOp x) ≤ 1 := by
  have he := at_most_one f x
  rw [count_eq] at he
  exact le_trans (le_add_of_nonneg_left (avg_empty f x)) he

lemma empty_cap (f : Ensemble d L) (x : V d L) : f.avg (emptyOp x) ≤ 1 := by
  have he := at_most_one f x
  rw [count_eq] at he
  exact le_trans (le_add_of_nonneg_right (avg_double f x)) he

lemma bounded_spin (f : Ensemble d L) (x y : V d L) :
    |f.avg (singletOp x y)| ≤ 13 := (avg_norm f _).trans (Pair.singlet_size x y)

lemma recorded_link (θ : V d L → ℝ) (xs : List (V d L))
    (hr : f.RecordedBy r) (hr' : (run θ f xs).RecordedBy r') (U : ℝ) (x y : V d L) :
    link (projectedEnsemble r') U x y =
      link (run θ (projectedEnsemble r) xs) U x y := by
  simp only [link,recorded_run θ xs hr hr']

end ExactHubbard.Coherent
