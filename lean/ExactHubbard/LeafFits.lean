-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Plateau
public import ExactHubbard.ContourProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c : ℝ} {i : ℕ} {s : G.Record} {X : Occupation d L}

lemma actual_factor (h : G.amplitude U b c s X ≠ 0) (hi : i ≤ G.k)
    {a : V d L} (ha : a ∈ G.centers i) :
    G.readWeight U b c i (G.tag s i a) (G.u U X i a) ≠ 0 := by
  intro hz
  apply h
  rw [tag,dite_eq_left hi] at hz
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨i,by omega⟩ : Fin (G.k+1)))
    (Finset.prod_eq_zero ha hz)

lemma fine_base {m : Mark} (h : admissibleMark i m)
    (hm : m = .thin ∨ m = .high ∨ m = .negative) : i = 0 := by
  by_contra hn
  rcases hm with rfl|rfl|rfl <;> simp [admissibleMark,hn] at h

theorem leaf_fits (hb : 0 < b) (hs : s ∈ G.leaves)
    (h : G.amplitude U b c s X ≠ 0) : G.Fits b U s X := by
  intro i hi a ha
  have hf := G.actual_factor h hi ha
  have had := fun (he : G.tag s i a ≠ .none) => (G.tag_origin (G.leaf_reached hs) hi he).1
  have hz (ht : G.tag s i a = .thin ∨ G.tag s i a = .high ∨ G.tag s i a = .negative) :
      i = 0 := fine_base (had (by rcases ht with ht|ht|ht <;> simp [ht])) ht
  let v := G.u U X i a
  have hm : (Real.sin (G.angle U b c i false v) * Real.sin (G.angle U b c i true v) ≠ 0) →
      i = 0 → (b/8 ≤ v ∧ v ≤ 1-3*b/4) ∨ 2+3*b/4 ≤ v ∨ v ≤ -(b/8) := by
    intro hne h₀
    have h' := G.neither_range hb hne
    rw [h₀] at h'
    have hh : mid b 0 = 3*b/4 := by norm_num [mid,prior,margin]; ring
    rwa [hh,show 3*b/4/6 = b/8 by ring] at h'
  dsimp only
  cases ht : G.tag s i a <;> rw [ht] at hf
  · trivial
  · exact G.allowed_full hb hf
  · exact G.allowed_low hb (right_ne_zero_of_mul hf)
  · exact G.neither_range hb hf
  · simp only [readWeight] at hf
    split at hf
    · rename_i hv
      rcases hm hf (hz (Or.inl ht)) with hw|hw|hw
      · exact hw
      · change 2+3*b/4 ≤ G.u U X i a at hw
        linarith [hv.2]
      · change G.u U X i a ≤ -(b/8) at hw
        linarith [hv.1]
    · contradiction
  · simp only [readWeight] at hf
    split at hf
    · rename_i hv
      rcases hm hf (hz (Or.inr (Or.inl ht))) with hw|hw|hw
      · unfold v at hw; linarith [hw.2]
      · exact hw
      · unfold v at hw; linarith
    · contradiction
  · simp only [readWeight] at hf
    split at hf
    · rename_i hv
      rcases hm hf (hz (Or.inr (Or.inr ht))) with hw|hw|hw
      · unfold v at hw; linarith [hw.1]
      · unfold v at hw; linarith
      · exact hw
    · contradiction

end ExactHubbard.Layout
