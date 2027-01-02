-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RecordEval
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {Z : Interaction d} {U b c a₀ μ : ℝ} {F : ReadCost d L}

/-- One block with every allowed mark, including the deterministic
fine labels of a base cube. -/
def ReadBound (Z : Interaction d) (U a₀ μ b c : ℝ) (F : ReadCost d L) : Prop :=
  ∀ i ≤ G.k, ∀ x ∈ G.centers i, ∀ φ : Vec d L,
    (∑ m ∈ labels i, (grand Z U a₀ μ Finset.univ 0 (G.outcome U b c i x m φ) -
      ∑ X, ‖G.outcome U b c i x m φ X‖^2 * F i x m X)) ≤ grand Z U a₀ μ Finset.univ 0 φ

def reserve (Z : Interaction d) (U a₀ μ b c : ℝ) (F : ReadCost d L) (ψ : Vec d L) (s : G.Record) :=
  let f := G.localized U b c s ψ
  grand Z U a₀ μ Finset.univ 0 f - ∑ X, ‖f X‖^2 * G.accumulated F s X

lemma reserve_one (hF : ∀ i a X, F i a .none X = 0)
    (h : G.ReadBound Z U a₀ μ b c F) (ψ : Vec d L)
    (s : G.Record) (i : ℕ) (hi : i ≤ G.k) (x : V d L) (hx : x ∈ G.centers i)
    (hs : G.tag s i x = .none) :
    ∑ t ∈ G.batch s i {x}, G.reserve Z U a₀ μ b c F ψ t ≤ G.reserve Z U a₀ μ b c F ψ s := by
  rw [G.single_batch hi hs]
  simp only [reserve,G.write_localized hi hx hs,G.write_sum hi hx hs F hF,
    mul_add,Finset.sum_add_distrib,← sub_sub]
  rw [Finset.sum_sub_distrib,Finset.sum_comm (s := labels i) (t := Finset.univ)
    (f := fun m X => ‖G.outcome U b c i x m (G.localized U b c s ψ) X‖^2 * G.accumulated F s X)]
  simp_rw [← Finset.sum_mul,G.outcome_mass]
  exact sub_le_sub (h i hi x hx _) le_rfl

lemma empty_localized (U b c : ℝ) (ψ : Vec d L) :
    G.localized U b c (fun _ _ => .none) ψ = ψ := by
  ext X
  simp [localized,amplitude,readWeight,weighted]

theorem all_records (hF : ∀ i a X, F i a .none X = 0)
    (h : G.ReadBound Z U a₀ μ b c F) (ψ : Vec d L) :
    ∑ s ∈ G.leaves, G.reserve Z U a₀ μ b c F ψ s ≤ grand Z U a₀ μ Finset.univ 0 ψ := by
  apply (G.read_sum _ (G.reserve_one hF h ψ)).trans_eq
  simp [reserve,G.empty_localized,accumulated,hF]

end ExactHubbard.Layout
