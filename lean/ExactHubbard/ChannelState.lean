-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SiteChannel
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L]

def step (x : V d L) (θ : ℝ) (f : Ensemble d L) : Ensemble d L :=
  let e := (Fintype.equivFin (Fin f.n × Fin 3)).symm
  ⟨_,fun i => branch (d := d) x θ (f.v (e i).1) (e i).2,by
    rw [Equiv.sum_comp e (fun p => ‖branch (d := d) x θ (f.v p.1) p.2‖^2)]
    rw [Fintype.sum_prod_type]
    simp_rw [branch_mass (d := d)]
    exact f.unit⟩

lemma step_avg (x : V d L) (θ : ℝ) (f : Ensemble d L) (A : Op d L) :
    (step x θ f).avg A = ∑ i, read (d := d) x θ (f.v i) A := by
  let e := (Fintype.equivFin (Fin f.n × Fin 3)).symm
  change (∑ i, expect A (branch (d := d) x θ (f.v (e i).1) (e i).2)) = _
  rw [Equiv.sum_comp e (fun p => expect A (branch (d := d) x θ (f.v p.1) p.2))]
  rw [Fintype.sum_prod_type]; rfl

lemma step_outside (x : V d L) (θ : ℝ) (f : Ensemble d L) {A : Op d L}
    {S : SetOfSites d L} (ha : OutsideCommute S A) (hx : x ∉ S) :
    (step x θ f).avg A = f.avg A := by
  rw [step_avg]
  exact Finset.sum_congr rfl fun i _ => outside x θ _ ha hx

def run (θ : V d L → ℝ) (f : Ensemble d L) : List (V d L) → Ensemble d L
  | [] => f
  | x :: xs => step x (θ x) (run θ f xs)

variable (θ : V d L → ℝ) (f : Ensemble d L)

lemma run_outside (xs : List (V d L)) {A : Op d L}
    {S : SetOfSites d L} (ha : OutsideCommute S A) (h : ∀ x ∈ xs, x ∉ S) :
    (run θ f xs).avg A = f.avg A := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [run,step_outside _ _ _ ha (h x (.head _))]
    exact ih fun y hy => h y (.tail _ hy)

def count (f : Ensemble d L) (x : V d L) := f.avg (defect (d := d) x)

lemma count_eq (x : V d L) : count f x = f.avg (emptyOp x) + f.avg (doubleOp x) := by
  simp only [count,Ensemble.avg,defect_mean,Finset.sum_add_distrib]

lemma count_nonneg (x : V d L) : 0 ≤ count f x := by
  rw [count_eq]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => emptyOp_expect_nonneg _ _)
    (Finset.sum_nonneg fun _ _ => doubleOp_expect_nonneg _ _)

lemma count_fixed (xs : List (V d L)) {x : V d L} (hx : x ∉ xs) :
    count (run θ f xs) x = count f x :=
  run_outside θ f xs ((Remove.outside_empty x).add (Remove.outside_double x))
    (fun _ hy h => hx ((Finset.mem_singleton.mp h) ▸ hy))

end ExactHubbard.Join
