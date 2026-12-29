-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Completion
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

lemma mark_total (U b c₅ : ℝ) (i : ℕ) (v : ℝ) :
    (∑ m : Mark, if admissibleMark i m then G.readWeight U b c₅ i m v ^ 2 else 0) = 1 := by
  have hu : (Finset.univ : Finset Mark) =
      {.none, .full, .low, .neither, .thin, .high, .negative} := rfl
  rw [hu]
  have angle_sum (f e : ℝ) :
      Real.cos f ^ 2 + (Real.sin f * Real.cos e)^2 + (Real.sin f * Real.sin e)^2 = 1 := by
    rw [mul_pow,mul_pow,add_assoc,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
      Real.cos_sq_add_sin_sq]
  have hv : v < 0 ∨ (0 ≤ v ∧ v < 3/2) ∨ 3/2 ≤ v := by grind
  have h := angle_sum (G.angle U b c₅ i false v) (G.angle U b c₅ i true v)
  by_cases hi : i = 0
  · rcases hv with h₁|⟨h₁,h₂⟩|h₁
    · have h₂ : v < 3/2 := by linarith
      simpa [admissibleMark,hi,readWeight,h₁,h₁.not_ge,h₂.not_ge,add_assoc] using h
    · simpa [admissibleMark,hi,readWeight,h₁,h₁.not_gt,h₂,h₂.not_ge,add_assoc] using h
    · have h₂ : 0 ≤ v := by linarith
      simpa [admissibleMark,hi,readWeight,h₁,h₁.not_gt,h₂,h₂.not_gt,add_assoc] using h
  · simpa [admissibleMark,hi,readWeight,add_assoc] using h

/-- A product measure on all choices, including those never inspected.
Off-grid coordinates receive the deterministic placeholder full. -/
def coin (U b c₅ : ℝ) (X : Occupation d L) (i : Fin (G.k+1)) (x : V d L) (m : Mark) :=
  if x ∈ G.centers i then
    if admissibleMark i m then G.readWeight U b c₅ i m (G.u U X i x) ^ 2 else 0
  else if m = .full then 1 else 0

def mass (U b c₅ : ℝ) (X : Occupation d L) (ω : G.Record) :=
  ∏ i, ∏ x, G.coin U b c₅ X i x (ω i x)

variable (U b c₅ : ℝ) (X : Occupation d L)
lemma coin_nonneg (i : Fin (G.k+1)) (x : V d L) (m : Mark) :
    0 ≤ G.coin U b c₅ X i x m := by
  unfold coin; split_ifs <;> positivity

lemma coin_total (i : Fin (G.k+1)) (x : V d L) :
    (∑ m, G.coin U b c₅ X i x m) = 1 := by
  by_cases h : x ∈ G.centers i
  · simp only [coin,ite_eq_left h]; exact G.mark_total _ _ _ _ _
  · simp [coin,h]

lemma coin_ok (i : Fin (G.k+1)) (x : V d L) (m : Mark) (h : G.coin U b c₅ X i x m ≠ 0) :
    admissibleMark i m := by
  unfold coin at h
  split at h
  · split at h
    · assumption
    · contradiction
  · split at h
    · exact Or.inl (by assumption)
    · contradiction

lemma mass_total : (∑ ω, G.mass U b c₅ X ω) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun i (f : V d L → Mark) => ∏ x, G.coin U b c₅ X i x (f x))]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun x _ => G.coin_total U b c₅ X i x

lemma positive_completion {ω : G.Record} (h : G.mass U b c₅ X ω ≠ 0) :
    ∃ s ∈ G.leaves, G.conforms s ω := by
  apply G.completion
  intro i y
  apply G.coin_ok U b c₅ X
  intro hz
  apply h
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (Finset.prod_eq_zero (Finset.mem_univ y) hz)

end Layout

end ExactHubbard
