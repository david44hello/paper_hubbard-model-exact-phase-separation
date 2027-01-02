-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SiteCounts
public import ExactHubbard.ChannelState
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] (θ : V d L → ℝ) (f : Ensemble d L)

def factor (xs : List (V d L)) (x : V d L) := if x ∈ xs then Real.cos (θ x) else 1

lemma run_empty (x : V d L) (xs : List (V d L)) (hn : xs.Nodup) :
    (run θ f xs).avg (emptyOp x) = factor θ xs x ^ 2 * f.avg (emptyOp x) := by
  induction xs with
  | nil => simp [run,factor]
  | cons y xs ih =>
    obtain ⟨hy,htail⟩ := List.nodup_cons.mp hn
    rw [run]
    by_cases he : x = y
    · subst y
      rw [step_avg]
      simp_rw [on_empty (d := d),← Finset.mul_sum]
      change _ * (run θ f xs).avg (emptyOp x) = _
      rw [ih htail]
      simp [factor,hy]
    · rw [step_outside _ _ _ (Remove.outside_empty x) (by simpa using Ne.symm he),ih htail]
      simp [factor,he]

lemma run_double (x : V d L) (xs : List (V d L)) (hn : xs.Nodup) :
    (run θ f xs).avg (doubleOp x) = factor θ xs x ^ 2 * f.avg (doubleOp x) := by
  induction xs with
  | nil => simp [run,factor]
  | cons y xs ih =>
    obtain ⟨hy,htail⟩ := List.nodup_cons.mp hn
    rw [run]
    by_cases he : x = y
    · subst y
      rw [step_avg]
      simp_rw [on_double (d := d),← Finset.mul_sum]
      change _ * (run θ f xs).avg (doubleOp x) = _
      rw [ih htail]
      simp [factor,hy]
    · rw [step_outside _ _ _ (Remove.outside_double x) (by simpa using Ne.symm he),ih htail]
      simp [factor,he]

lemma count_le (x : V d L) (xs : List (V d L)) (hn : xs.Nodup) :
    count (run θ f xs) x ≤ count f x := by
  rw [count_eq,run_empty θ f x xs hn,run_double θ f x xs hn,← mul_add,← count_eq]
  refine mul_le_of_le_one_left (count_nonneg f x) ?_
  unfold factor
  split
  · nlinarith [Real.sin_sq_add_cos_sq (θ x),sq_nonneg (Real.sin (θ x))]
  · norm_num

lemma run_hop {x y : V d L} (hne : x ≠ y) (xs : List (V d L)) (hn : xs.Nodup) :
    (run θ f xs).avg (bondHopD x y) = factor θ xs x * factor θ xs y * f.avg (bondHopD x y) := by
  induction xs with
  | nil => simp [run,factor]
  | cons z xs ih =>
    obtain ⟨hz,hn⟩ := List.nodup_cons.mp hn
    rw [run]
    by_cases he : z = x ∨ z = y
    · rw [step_avg]
      simp_rw [on_hop hne he,← Finset.mul_sum]
      change _ * (run θ f xs).avg (bondHopD x y) = _
      rw [ih hn]
      rcases he with rfl | rfl <;> simp [factor,hne,Ne.symm hne,hz] <;> split_ifs <;> ring
    · rw [step_outside _ _ _ (outsideCommute_bondHopD x y) (by simpa using he),ih hn]
      simp [factor,Ne.symm (not_or.mp he).1,Ne.symm (not_or.mp he).2]

lemma step_spin (x y z : V d L) :
    |(step z (θ z) f).avg (singletOp x y) - f.avg (singletOp x y)| ≤ 26 * count f z := by
  rw [step_avg,Ensemble.avg,← Finset.sum_sub_distrib,count,Ensemble.avg,Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => spin_change _ _ _ _ _)

def touched (f : Ensemble d L) (xs : List (V d L)) (x : V d L) :=
  if x ∈ xs then count f x else 0

lemma run_spin {x y : V d L} (hne : x ≠ y) (xs : List (V d L)) (hn : xs.Nodup) :
    |(run θ f xs).avg (singletOp x y) - f.avg (singletOp x y)| ≤
      26 * (touched f xs x + touched f xs y) := by
  induction xs with
  | nil => simp [run,touched]
  | cons z xs ih =>
    obtain ⟨hz,hn⟩ := List.nodup_cons.mp hn
    rw [run]
    by_cases he : z = x ∨ z = y
    · apply (abs_sub_le _ ((run θ f xs).avg (singletOp x y)) _).trans
      have hh := step_spin θ (run θ f xs) x y z
      rw [count_fixed θ f xs hz] at hh
      refine (add_le_add hh (ih hn)).trans_eq ?_
      rcases he with rfl|rfl <;> simp [touched,hne,Ne.symm hne,hz] <;> split_ifs <;> ring
    · rw [step_outside _ _ _ (Remove.outside_pair x y) (by simpa using he)]
      simpa only [touched,List.mem_cons,Ne.symm (not_or.mp he).1,Ne.symm (not_or.mp he).2,
        false_or] using ih hn

end ExactHubbard.Join
