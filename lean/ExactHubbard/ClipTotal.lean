-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ClipLink
public import ExactHubbard.ClipTerms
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

lemma clip_links (hu : 4 ≤ U) (hr : 1 ≤ polaronR d U) (hl : 3 ≤ L)
    (A S : Region d L) (hf : f.RecordedBy r)
    (hf' : (clip (polaronR d U) S A f).RecordedBy r') :
    let R := polaronR d U
    let Y := clip R S A f
    (∑ x ∈ A, ∑ y ∈ A, link Y U x y) -
        (∑ x ∈ A, ∑ y ∈ A, link (projectedEnsemble r') U x y) ≤
      (∑ x ∈ A, ∑ y ∈ A, link f U x y) -
        (∑ x ∈ A, ∑ y ∈ A, link (projectedEnsemble r) U x y) +
          4 * (d.toNat:ℝ) * ∑ x ∈ A, bondDebit R S A f x := by
  intro R Y
  let w := bondDebit R S A f
  refine le_trans ?_ (add_le_add_right (neighbor_both hl A w (debit_nonneg hr S A f)) _)
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  split
  · rename_i ha
    rw [recorded_link (thetaS d R S A) (lostSites d R S A).toList hf hf']
    exact clip_link hu hr hx hy ha S hf
  rename_i hn
  simp [link,hn]

end ExactHubbard.Coherent
