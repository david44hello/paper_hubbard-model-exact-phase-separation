-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ThreeSite
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L}

/-- The incoming and outgoing projectors explicitly specify how many
doubly occupied sites the hop removes. -/
def lowering (S : SetOfSites d L) (k : ℕ) : Op d L :=
  localDoublonProj (d := d) S k * LinearMap.adjoint (hops S) *
    localDoublonProj (d := d) S (k+1)

theorem minus_eq (S : SetOfSites d L) :
    minus S = ∑ k ∈ Finset.range S.card, lowering S k := by
  rw [minus,plus,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change star (_ * _ * _) = _
  rw [star_mul,star_mul,LinearMap.star_eq_adjoint,LinearMap.star_eq_adjoint,
    LinearMap.star_eq_adjoint,adjoint_eq_of_isSymmetric (localDoublonProj_isSymmetric S k),
    adjoint_eq_of_isSymmetric (localDoublonProj_isSymmetric S (k+1)),← mul_assoc]
  rfl

lemma outside_hops (S : SetOfSites d L) : OutsideCommute S (hops S) := by
  unfold hops
  refine OutsideCommute.smul (outsideCommute_sum S _ S fun x hx =>
    outsideCommute_sum S _ S fun y hy => ?_) _
  split
  · apply OutsideCommute.neg
    exact outsideCommute_sum Finset.univ _ S fun σ _ =>
      (OutsideCommute.generator hx hy).add (OutsideCommute.generator hy hx)
  · exact OutsideCommute.zero S

lemma outside_plus (S : SetOfSites d L) : OutsideCommute S (plus S) :=
  outsideCommute_sum _ _ S fun j _ =>
    ((outsideCommute_localDoublonProj S (j+1)).mul (outside_hops S)).mul
      (outsideCommute_localDoublonProj S j)

lemma commute_hops (S : SetOfSites d L) : Commute (hops S) (localElectrons S) := by
  unfold hops
  refine Commute.smul_left (Commute.sum_left _ _ _ fun x hx =>
    Commute.sum_left _ _ _ fun y hy => ?_) _
  split
  · apply Commute.neg_left
    exact Commute.sum_left _ _ _ fun σ _ =>
      (commute_localElectrons_bilinear hx hy).add_left (commute_localElectrons_bilinear hy hx)
  · exact Commute.zero_left _

lemma lower_electrons (S : SetOfSites d L) (k : ℕ) :
    Commute (lowering S k) (localElectrons S) :=
  ((commute_localElectrons_localDoublonProj S k).mul_left
    (commute_localElectrons_adjoint (commute_hops S))).mul_left
    (commute_localElectrons_localDoublonProj S _)

lemma doublon_left (S : SetOfSites d L) (k : ℕ) :
    localDoublons S * localDoublonProj (d := d) S k =
      (k:ℂ) • localDoublonProj (d := d) S k := by
  apply LinearMap.ext
  intro ψ
  ext X
  rw [Module.End.mul_apply,LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,
    localDoublons_apply,localDoublonProj_apply]
  split
  · rename_i h
    rw [h]
  · simp

theorem lowering_identity (S : SetOfSites d L) (k : ℕ) :
    localDoublons S * lowering S k = lowering S k * localDoublons S - lowering S k := by
  have h := ((commute_localDoublons_iff S (localDoublons S)).mp (Commute.refl _) (k+1)).eq
  unfold lowering
  rw [← mul_assoc,← mul_assoc,doublon_left, mul_assoc _ (localDoublonProj (d := d) S (k+1)),
    ← h,doublon_left]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,Algebra.smul_mul_assoc]
  push_cast
  rw [add_smul,one_smul,add_sub_cancel_right]

theorem vacancy_identity (S : SetOfSites d L) (k : ℕ) :
    localVacancies S * lowering S k = lowering S k * localVacancies S - lowering S k := by
  rw [localVacancies_eq,add_mul,mul_add,sub_mul,mul_sub,
      Algebra.smul_mul_assoc,Algebra.mul_smul_comm,one_mul,mul_one,
      ← (lower_electrons S k).eq,lowering_identity]
  abel

end BeforeCut

end FixedU
