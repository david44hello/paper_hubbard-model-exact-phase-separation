-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CoherentTrace
public import ExactHubbard.LocalTerms
public import FixedU.Count
public import FixedU.LocalBracket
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

variable {d : Dim} {L : ℕ} [NeZero L]
    {α β γ δ X ι κ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype X] [Fintype ι] [Fintype κ]
    {W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Fock γ}
    {q : ι → ℤ} {a : X → ℤ}
    {u : ι → X → Fock α} {A : SetOfSites d L}

def holesAt (A : SetOfSites d L) (Y : Occupation d L) :=
  (A.filter fun x => (x,0) ∉ Y ∧ (x,1) ∉ Y).card

def pairsAt (A : SetOfSites d L) (Y : Occupation d L) :=
  (A ∩ doublons (d := d) Y).card

def signed (A : SetOfSites d L) (Y : Occupation d L) : ℤ :=
  (holesAt (d := d) A Y : ℤ) - pairsAt (d := d) A Y

lemma signed_missing (A : SetOfSites d L) (Y : Occupation d L) :
    (signed (d := d) A Y:ℝ) = missing (d := d) A Y := by
  rw [missing_formula]
  simp [signed,holesAt,pairsAt]

lemma charge_entry {T : Op d L} (h : LocalOn A T)
    {Y Y' : Occupation d L} {z : ℂ} (hne : T (EuclideanSpace.single Y' z) Y ≠ 0) :
    signed (d := d) A Y = signed (d := d) A Y' := by
  have hh := (same_counts (number_entry h.outside h.electrons hne).symm).2
  rw [← signed_missing,← signed_missing] at hh
  exact_mod_cast hh

def eval (T : Op d L) (ρ : Occupation d L → Occupation d L → ℂ) : ℂ :=
  ∑ Y, ∑ Y', T (EuclideanSpace.single Y' 1) Y * ρ Y Y'

theorem local_right (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1)
    (hu : ∀ i x, ExteriorCount (q i) (a x) (u i x))
    (v : κ → Occupation d L → Fock β) {T : Op d L} (ht : LocalOn A T) :
    eval (d := d) T (rightTrace W w q a (holesAt (d := d) A) (pairsAt (d := d) A) u v) =
      (mass u:ℂ) * eval (d := d) T (gram v) := by
  rw [eval,eval,Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y' _ => ?_
  by_cases h : T (EuclideanSpace.single Y' 1) Y = 0
  · simp only [h,zero_mul,mul_zero]
  rw [trace_right hW hw hu v (charge_entry ht h)]
  ring

theorem local_left (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1)
    (q : ι → ℤ) (k l : X → ℕ) (u : ι → Occupation d L → Fock α)
    (v : κ → X → Fock β) (T : Op d L) :
    eval (d := d) T (leftTrace W w q k l u v) =
      eval (d := d) T (gram u) * (mass v:ℂ) := by
  simp only [eval,trace_left hW hw,Finset.sum_mul,mul_assoc]

end ExactHubbard.Coherent
