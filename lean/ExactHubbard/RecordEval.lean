-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WriteMark
public import ExactHubbard.OneRead
public import ExactHubbard.TreeProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {j : ℕ} {x : V d L}

abbrev ReadCost (d : Dim) (L : ℕ) := ℕ → V d L → Mark → Occupation d L → ℝ

def accumulated (F : ReadCost d L) (s : G.Record) (X : Occupation d L) :=
  ∑ i : Fin (G.k+1), ∑ a ∈ G.centers i, F i a (s i a) X

lemma write_sum (hj : j ≤ G.k) (hx : x ∈ G.centers j) (hs : G.tag s j x = .none)
    (F : ReadCost d L) (hn : ∀ i a X, F i a .none X = 0) (m : Mark) (X : Occupation d L) :
    G.accumulated F (G.writeMark s j x m) X = F j x m X + G.accumulated F s X := by
  let z : Fin (G.k+1) := ⟨j,by omega⟩
  have h0 : s z x = .none := by rw [tag,dite_eq_left hj] at hs; exact hs
  have he (i : Fin (G.k+1)) (a : V d L) :
      F i a (G.writeMark s j x m i a) X =
      (if i = z then if a = x then F j x m X else 0 else 0) + F i a (s i a) X := by
    by_cases hi : i = z
    · subst i
      by_cases ha : a = x
      · subst a; simp [writeMark,fill,z,show s ⟨j,by omega⟩ x = .none from h0,hn]
      · simp [writeMark,fill,ha]
    · have hv : i.val ≠ j := fun h => hi (Fin.ext h)
      simp [writeMark,fill,hi,hv]
  simp only [accumulated,he,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single z]
  · simp [show x ∈ G.centers z from hx]
  · intro i _ hi; simp [hi]
  · simp

lemma write_amplitude (hj : j ≤ G.k) (hx : x ∈ G.centers j) (hs : G.tag s j x = .none)
    (U b c : ℝ) (m : Mark) (X : Occupation d L) :
    G.amplitude U b c (G.writeMark s j x m) X =
    G.readWeight U b c j m (G.u U X j x) * G.amplitude U b c s X := by
  let z : Fin (G.k+1) := ⟨j,by omega⟩
  let w := fun (i : Fin (G.k+1)) a l => G.readWeight U b c i l (G.u U X i a)
  have h0 : s z x = .none := by rw [tag,dite_eq_left hj] at hs; exact hs
  have he (i : Fin (G.k+1)) (a : V d L) :
      w i a (G.writeMark s j x m i a) =
      (if i = z then if a = x then w z x m else 1 else 1) * w i a (s i a) := by
    by_cases hi : i = z
    · subst i
      by_cases ha : a = x
      · subst a
        rw [h0,show G.writeMark s j x m z x = m by simp [z,writeMark,fill]]
        simp [w,readWeight]
      · simp [writeMark,fill,ha]
    · have hv : i.val ≠ j := fun h => hi (Fin.ext h)
      simp [writeMark,fill,hi,hv]
  unfold w at he
  simp only [amplitude,he,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single z]
  · simp [show x ∈ G.centers z from hx,z]
  · intro i _ hi; simp [hi]
  · simp

def outcome (U b c : ℝ) (j : ℕ) (x : V d L) (m : Mark) (ψ : Vec d L) :=
  weighted (d := d) (fun X => G.readWeight U b c j m (G.u U X j x)) ψ

lemma write_localized (hj : j ≤ G.k) (hx : x ∈ G.centers j) (hs : G.tag s j x = .none)
    (U b c : ℝ) (m : Mark) (ψ : Vec d L) :
    G.localized U b c (G.writeMark s j x m) ψ =
      G.outcome U b c j x m (G.localized U b c s ψ) := by
  unfold localized outcome
  rw [mask_twice]
  exact congrArg (fun f => weighted (d := d) f ψ) (funext (G.write_amplitude hj hx hs U b c m))

lemma outcome_mass (U b c : ℝ) (j : ℕ) (x : V d L) (ψ : Vec d L) (X : Occupation d L) :
    ∑ m ∈ labels j, ‖G.outcome U b c j x m ψ X‖^2 = ‖ψ X‖^2 := by
  simp only [outcome,weighted,Complex.norm_real,Real.norm_eq_abs,
    norm_mul,mul_pow,sq_abs,← Finset.sum_mul]
  rw [labels,Finset.sum_filter,G.mark_total,one_mul]

end ExactHubbard.Layout
