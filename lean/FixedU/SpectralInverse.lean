-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SpectralCoeff
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

def inverseD (S : SetOfSites d L) (A : Op d L) : Op d L :=
  ∑ i ∈ Finset.range (S.card+1), ∑ j ∈ Finset.range (S.card+1),
    ((i:ℂ)-(j:ℂ))⁻¹ • (localDoublonProj S i * A * localDoublonProj S j)


lemma inv_row (S : SetOfSites d L) (A : Op d L) (ψ : Vec d L) (X : Occupation d L) :
    let k := (S ∩ doublons (d := d) X).card
    inverseD S A ψ X = ∑ j ∈ Finset.range (S.card+1),
      ((k:ℂ)-(j:ℂ))⁻¹ * A (localDoublonProj S j ψ) X := by
  intro k
  have hk : k ∈ Finset.range (S.card+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left))
  rw [inverseD,end_sum_apply,Finset.sum_eq_single k]
  · rw [end_sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply,PiLp.smul_apply,Module.End.mul_apply,Module.End.mul_apply,
      localDoublonProj_apply,ite_eq_left (show (S ∩ doublons (d := d) X).card = k from rfl)]
    rfl
  · intro i _ hi
    rw [end_sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [LinearMap.smul_apply,PiLp.smul_apply,Module.End.mul_apply,Module.End.mul_apply,
      localDoublonProj_apply,ite_eq_right (show (S ∩ doublons (d := d) X).card ≠ i from hi.symm),
      smul_zero]
  · exact fun h => (h hk).elim

lemma inv_row_bound (S : SetOfSites d L) (A : Op d L) (ψ : Vec d L) (X : Occupation d L) :
    ‖inverseD S A ψ X‖ ^ 2 ≤
      4 * ∑ j ∈ Finset.range (S.card+1), ‖A (localDoublonProj S j ψ) X‖ ^ 2 := by
  let k := (S ∩ doublons (d := d) X).card
  let z := fun j : ℕ => A (localDoublonProj S j ψ) X
  let u := fun j : ℕ => ((k:ℂ)-(j:ℂ))⁻¹
  rw [inv_row]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [norm_mul]
  exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (S.card+1))
    (fun j => ‖u j‖) (fun j => ‖z j‖)).trans
    (mul_le_mul_of_nonneg_right (spectral_coeff k _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma local_partition_norm (S : SetOfSites d L) (ψ : Vec d L) :
    (∑ j ∈ Finset.range (S.card+1), ‖localDoublonProj S j ψ‖^2) = ‖ψ‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  let k := (S ∩ doublons (d := d) X).card
  rw [Finset.sum_eq_single k]
  · rw [localDoublonProj_apply,ite_eq_left (show (S ∩ doublons (d := d) X).card = k from rfl)]
  · intro i _ hi
    rw [localDoublonProj_apply,ite_eq_right (show (S ∩ doublons (d := d) X).card ≠ i from hi.symm)]
    simp
  · exact fun h => (h (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left)))).elim

theorem inverseD_bound (S : SetOfSites d L) (A : Op d L) :
    onorm (d := d) (inverseD S A) ≤ 2 * onorm (d := d) A := by
  have hA := onorm_nonneg (d := d) A
  have hb : 0 ≤ 2 * onorm (d := d) A := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun ψ => ?_
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  change ‖inverseD S A ψ‖ ^ 2 ≤ (2 * onorm (d := d) A * ‖ψ‖)^2
  have hh := Finset.sum_le_sum (s := Finset.univ) fun X _ => inv_row_bound S A ψ X
  rw [← Finset.mul_sum,Finset.sum_comm (s := Finset.univ) (t := Finset.range (S.card+1))] at hh
  simp only [← PiLp.norm_sq_eq_of_L2] at hh
  apply hh.trans
  rw [mul_pow,mul_pow,← local_partition_norm S ψ,mul_assoc,Finset.mul_sum (a := onorm (d := d) A ^ 2)]
  norm_num
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((LinearMap.toContinuousLinearMap A).le_opNorm _) _

end BeforeCut

end FixedU
