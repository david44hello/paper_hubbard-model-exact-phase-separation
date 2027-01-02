-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PhaseBand
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb Join Leaf
variable {L : ℕ} [NeZero L] (G : Layout d L)
  {A T : SetOfSites d L} {ψ : Vec d L}

def fringes (T A : SetOfSites d L) := A.filter fun x => G.fraction T x ≠ 1

lemma site_residual (f : Ensemble d L) (x : V d L) (ht : T ⊆ G.centers 0)
    (hs : ∀ y ∉ A, G.fraction T y = 0) :
    (if x ∈ A then f.avg (emptyOp x) - f.avg (doubleOp x) else 0) ≤
      G.fraction T x * (f.avg (emptyOp x) - f.avg (doubleOp x)) +
      if x ∈ G.fringes T A then count f x else 0 := by
  by_cases hx : x ∈ A
  · by_cases hw : G.fraction T x = 1
    · simp [fringes,hx,hw]
    simp only [fringes,Finset.mem_filter,hx,hw,ne_eq,not_false_eq_true,and_self,
      ite_true,Join.count_eq]
    have hf := G.fraction_mem ht x
    linarith only [mul_nonneg hf.1 (avg_empty f x),avg_double f x,
      mul_le_of_le_one_left (avg_double f x) hf.2]
  simp [fringes,hx,hs x hx]

lemma charge_with_remainder (hn : ‖ψ‖ = 1) (ht : T ⊆ G.centers 0)
    (hs : ∀ y ∉ A, G.fraction T y = 0) :
    let f := Pure (d := d) ψ hn
    f.avg (chargeOp A) ≤ (∑ X, ‖ψ X‖^2 * ∑ a ∈ T, G.cubeCharge X a) +
      ∑ x ∈ G.fringes T A, count f x := by
  intro f
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => G.site_residual f x ht hs
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.univ_inter,
    Finset.sum_sub_distrib] at h
  rw [chargeOp,avg_sub,localVacancies,localDoublons,avg_sum,avg_sum,← G.mean_fraction hn]
  exact h

end ExactHubbard.Layout
