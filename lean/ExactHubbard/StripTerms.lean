-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

def shortNorm (Z : Interaction d) (L : ℕ) [NeZero L] (S : SetOfSites d L) :=
  onorm (d := d) (restrict Z.short L S)
def tailNorm (Z : Interaction d) (L : ℕ) [NeZero L] (S : SetOfSites d L) :=
  onorm (d := d) (restrict Z.tail L S)

lemma internal_bound (hA : Z.BoundsAt U C₀ ε L) (f : Ensemble d L) (S : SetOfSites d L) :
    |internal f Z U S| ≤ polaronR d U ^ 2 *
      (shortNorm Z L S * (∑ x ∈ S, count f x) + tailNorm Z L S) := by
  rw [internal,abs_mul,abs_of_nonneg (sq_nonneg _),Interaction.term,Pi.add_apply,avg_add]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (avg_defects f hA S) (avg_norm f _))) (sq_nonneg _)

lemma on_empty_set (hA : Z.BoundsAt U C₀ ε L) (f : Ensemble d L) :
    internal f Z U ∅ = 0 := by
  rw [internal,Interaction.term,Pi.add_apply,hA.1.1.zero,hA.2.1.1.zero,add_zero,avg_zero,mul_zero]

namespace Strip
variable (T : Strip d L U) (f : Ensemble d L)

def charge (Z : Interaction d) (S : SetOfSites d L) :=
  if Disjoint S T.S then 0 else shortNorm Z L S * (∑ x ∈ S, count f x) + tailNorm Z L S

lemma charge_nn (Z : Interaction d) (S : SetOfSites d L) : 0 ≤ T.charge f Z S := by
  unfold charge
  split
  · exact le_rfl
  · exact add_nonneg (mul_nonneg (onorm_nonneg _)
      (Finset.sum_nonneg fun _ _ => count_nonneg _ _)) (onorm_nonneg _)

lemma term_change (hA : Z.BoundsAt U C₀ ε L) (S : SetOfSites d L) :
    internal (T.applyTo f) Z U S ≤ internal f Z U S + 2 * polaronR d U ^ 2 * T.charge f Z S := by
  by_cases hd : Disjoint S T.S
  · have h : ∀ x ∈ T.S.toList, x ∉ S := fun _ hx hs =>
      Finset.disjoint_left.mp hd hs (Finset.mem_toList.mp hx)
    have hloc : OutsideCommute S (Z.term L S) :=
      ((hA.1.1 S).2.1).add ((hA.2.1.1 S).2.1)
    rw [internal,internal,applyTo,run_outside _ _ _ hloc h,charge,ite_eq_left hd,
      mul_zero,add_zero]
  rw [charge,ite_eq_right hd]
  have hc : ∑ x ∈ S, count (T.applyTo f) x ≤ ∑ x ∈ S, count f x :=
    Finset.sum_le_sum fun x _ => count_le _ _ _ _ T.S.nodup_toList
  have hb := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (sq_nonneg (polaronR d U)) (show 0 ≤ shortNorm Z L S from onorm_nonneg _))
  linarith only [(abs_le.mp (internal_bound hA f S)).1,
    (abs_le.mp (internal_bound hA (T.applyTo f) S)).2,hb]

end Strip

end ExactHubbard.Join
