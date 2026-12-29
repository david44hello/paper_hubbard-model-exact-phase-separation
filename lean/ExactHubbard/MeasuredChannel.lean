-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThreeChannel
public import ExactHubbard.JointTrial
public import ExactHubbard.RadiusCriterion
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

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {X : Occupation d L}

lemma interior_sign (A : SetOfSites d L) (X : Occupation d L) (q : ℤ) (l : ℕ) :
    phase ((q+signed (d := d) A X)*l) * phase (((X ∩ Swap.sites (d := d) A).card:ℤ)*l) =
      phase ((q+A.card)*l) := by
  apply erase_phase
  have he : X ∩ Swap.sites (d := d) A = X.filter fun p => p.1 ∈ A := by
    ext p; simp [Swap.sites]
  rw [he]
  have hh := signed_missing A X
  unfold missing at hh
  exact_mod_cast hh

end ExactHubbard.Coherent
