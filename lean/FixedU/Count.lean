-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Comparison
public import FixedU.Space
public import WeakExchange.CellBudgetCells
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L]

lemma missing_formula (B : SetOfSites d L) (X : Occupation d L) :
    missing (d := d) B X =
    ((B.filter fun x => (x,0) ∉ X ∧ (x,1) ∉ X).card : ℝ) -
    ((B ∩ doublons (d := d) X).card : ℝ) := by
  have he : ((X.filter fun p => p.1 ∈ B).card : ℝ) =
      ∑ x ∈ B, ∑ i : Fin 2, if (x,i) ∈ X then (1:ℝ) else 0 := by
    have eq : X.filter (fun p => p.1 ∈ B) =
        (B ×ˢ (Finset.univ : Finset (Fin 2))).filter (fun p => p ∈ X) := by
      ext p; simp [and_comm]
    rw [eq,← Finset.sum_boole,Finset.sum_product]
  have hi : B ∩ doublons (d := d) X = B.filter fun x => (x,0) ∈ X ∧ (x,1) ∈ X := by
    ext x; simp [doublons]
  rw [missing,he,hi,← Finset.sum_boole,← Finset.sum_boole,
    show (B.card : ℝ) = ∑ _x ∈ B, (1:ℝ) by simp,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0:Fin 2)) ∈ X <;> by_cases h1 : (x, (1:Fin 2)) ∈ X <;> norm_num [h0,h1]

lemma origin_count {q : ℕ} (hq : q ≤ L) (x : V d L) :
    (∑ z : V d L, if x ∈ cube q z then (1:ℝ) else 0) = (q:ℝ)^d.toNat := by
  have h (z : V d L) : x ∈ cube q z ↔ x-z ∈ cube q (0 : V d L) := by simp [cube]
  simp_rw [h]
  refine (Equiv.sum_comp (Equiv.subLeft x) (fun y => if y ∈ cube q (0 : V d L) then (1:ℝ) else 0)).trans ?_
  rw [Finset.sum_boole]
  simp [cube_card q hq]

lemma cover_count {q : ℕ} (hq : q ≤ L) (A : SetOfSites d L) :
    (∑ z : V d L, ((cube q z ∩ A).card : ℝ)) = (q:ℝ)^d.toNat * A.card := by
  have h (z : V d L) : ((cube q z ∩ A).card : ℝ) =
      ∑ x ∈ A, if x ∈ cube q z then (1:ℝ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp [and_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [origin_count (d := d) hq,mul_comm]

lemma double_mean (ψ : Vec d L) :
    expect (D d L) ψ = ∑ X : Occupation d L, ‖ψ X‖^2 * (doublons (d := d) X).card := by
  rw [expect,PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [D_apply,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow,mul_comm]

/-- Averaging the replacement discrepancy over every origin costs exactly
the cube volume times the total double-occupation expectation. -/
theorem replacement_sum (ψ : Vec d L) (u : ℝ) {q : ℕ} (hq : q ≤ L) :
    (∑ z : V d L, countMean ψ (centered (d := d) q z u)
      (fun X => vacantCount (d := d) q z X - u)) = (q : ℝ)^d.toNat * expect (D d L) ψ := by
  unfold countMean
  rw [Finset.sum_comm,double_mean,Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  have eq (z : V d L) : |centered (d := d) q z u X - (vacantCount (d := d) q z X - u)| =
      ((cube q z ∩ doublons (d := d) X).card : ℝ) := by
    rw [centered,missing_formula,vacantCount,sub_sub_sub_cancel_right,sub_right_comm,
      sub_self,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  simp_rw [eq]
  rw [← Finset.mul_sum, cover_count (d := d) hq]
  ring

end FixedU
