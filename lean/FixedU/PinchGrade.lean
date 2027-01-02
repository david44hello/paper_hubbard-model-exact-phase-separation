-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HopGrade
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Family d L}

def diag : Family d L →ₗ[ℂ] Family d L where
  toFun F S := pinchDoublons S (F S)
  map_add' F G := by
    funext S
    simp only [pinchDoublons,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' z F := by
    funext S
    simp only [pinchDoublons,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,
      RingHom.id_apply,Finset.smul_sum]

lemma diag_apply (F : Family d L) (S : SetOfSites d L) :
    diag F S = pinchDoublons S (F S) := rfl

lemma diag_bound (κ : ℝ) (F : Family d L) : weight κ (diag F) ≤ weight κ F := by
  refine Finset.sup'_le _ _ fun x _ => le_trans ?_ (weight_at le_rfl x)
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · exact mul_le_mul_of_nonneg_left (onorm_pinchDoublons_le S (F S)) (Real.exp_pos _).le
  · exact le_rfl

lemma diag_fixed (h : ∀ S, Commute (A S) (localDoublons S)) (hl : ∀ S, OutsideCommute S (A S)) :
    diag A = A := by
  funext S
  apply Grade.same _ (hl S)
  rw [Grade,(commute_D_of_local (hl S) (h S)).eq,sub_self,zero_smul]

lemma diag_diag (A : Family d L) : diag (diag A) = diag A := by
  funext S
  rw [diag_apply,diag_apply,pinchDoublons]
  simp only [pinchDoublons,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · rw [← mul_assoc,← mul_assoc,localDoublonProj_mul,ite_eq_left rfl,mul_assoc,
      localDoublonProj_mul,ite_eq_left rfl]
  · intro j _ hji
    rw [← mul_assoc,← mul_assoc,localDoublonProj_mul,ite_eq_right hji.symm]
    simp
  · exact fun h => absurd hi h

lemma poly_bracket (ha : ∀ S, LocalOn S (A S)) (hb : ∀ S, LocalOn S (B S))
    (S : SetOfSites d L) : LocalOn S (bracket A B S) := by
  refine LocalOn.finset_sum _ _ fun T _ => LocalOn.finset_sum _ _ fun F _ => ?_
  split
  · rename_i h
    have ht := (ha T).mono (show T ⊆ S by rw [← h.1]; exact Finset.subset_union_left)
    have hf := (hb F).mono (show F ⊆ S by rw [← h.1]; exact Finset.subset_union_right)
    exact (ht.mul hf).sub (hf.mul ht)
  · exact .zero

lemma poly_zero (S : SetOfSites d L) : LocalOn S (vZeroTerm S) := by
  refine .smul _ (.finset_sum _ _ fun x hx => .finset_sum _ _ fun y hy => ?_)
  split
  · rename_i h
    unfold bondHopD
    rw [h.2]
    exact LocalOn.pinch (.neg (.finset_sum _ _ fun _ _ => .add (.gen hx hy) (.gen hy hx)))
  · exact .zero

lemma exchange_diag : diag (bracket (plus : Family d L) minus) = bracket plus minus := by
  funext S
  exact (bracket_neutral S).same (poly_bracket local_plus local_minus S).outside

lemma mixed_plus : diag (bracket (plus : Family d L) vZeroTerm) = 0 := by
  funext S
  exact (bracket_raises S).off (poly_bracket local_plus poly_zero S).outside one_ne_zero

lemma mixed_minus : diag (bracket (minus : Family d L) vZeroTerm) = 0 := by
  funext S
  exact (bracket_lowers S).off (poly_bracket local_minus poly_zero S).outside (by norm_num)

lemma zero_diag : diag (vZeroTerm : Family d L) = vZeroTerm :=
  diag_fixed localDecomposition_vZero_explicit.doublons localDecomposition_vZero_explicit.outside

end BeforeCut

end FixedU
