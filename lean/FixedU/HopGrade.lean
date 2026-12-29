-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Grade
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L} {X Y : Op d L}
    {A B : Family d L} {z w : ℂ}

theorem Grade.same (h : Grade 0 X) (hx : OutsideCommute S X) :
    pinchDoublons S X = X := by
  have ht : Commute X (localDoublons S) := by
    rw [Grade,local_change_D hx,zero_smul,sub_eq_zero] at h
    exact h.symm
  have hct := (commute_localDoublons_iff S X).mp ht
  apply LinearMap.ext
  intro ψ
  ext Y
  let k := (S ∩ doublons (d := d) Y).card
  have hk : k ∈ Finset.range (S.card+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left))
  have he (i : ℕ) : localDoublonProj S i * X * localDoublonProj S i = localDoublonProj S i * X := by
    rw [mul_assoc,(hct i).eq,← mul_assoc,localDoublonProj_mul,ite_eq_left rfl]
  rw [pinchDoublons,end_sum_apply]
  simp_rw [he,Module.End.mul_apply,localDoublonProj_apply]
  rw [Finset.sum_ite_eq,ite_eq_left hk]

lemma local_hopping (S : SetOfSites d L) : LocalOn S (hops S) := by
  refine .smul _ (.finset_sum _ _ fun x hx => .finset_sum _ _ fun y hy => ?_)
  split
  · exact .neg (.finset_sum _ _ fun _ _ => .add (.gen hx hy) (.gen hy hx))
  · exact .zero

lemma local_plus (S : SetOfSites d L) : LocalOn S (plus S) :=
  .finset_sum _ _ fun _ _ => .mul (.mul (.doublonProj S _) (local_hopping S)) (.doublonProj S _)

lemma local_minus (S : SetOfSites d L) : LocalOn S (minus S) := by
  have h : ∀ {X : Op d L}, LocalOn S X → LocalOn S (star X) := by
    intro Y hy
    induction hy with
    | zero => rw [star_zero]; exact .zero
    | one => rw [star_one]; exact .one
    | gen ha hb =>
      rw [star_mul,LinearMap.star_eq_adjoint,LinearMap.star_eq_adjoint,create,
        LinearMap.adjoint_adjoint]
      exact .gen hb ha
    | add _ _ h k => rw [star_add];exact .add h k
    | sub _ _ h k => rw [star_sub];exact .sub h k
    | neg _ h => rw [star_neg]; exact .neg h
    | smul c _ h => rw [star_smul];exact .smul _ h
    | mul _ _ h k => rw [star_mul]; exact .mul k h
  exact h (local_plus S)

lemma plus_grade (S : SetOfSites d L) : Grade 1 (plus S) := by
  refine Grade.sum _ _ fun i _ => ?_
  have h := Grade.block (local_hopping S).outside (i+1) i
  rwa [Nat.cast_add,Nat.cast_one,add_sub_cancel_left] at h

lemma minus_grade (S : SetOfSites d L) : Grade (-1) (minus S) := by
  have h := congrArg star (show D d L * plus S - plus S * D d L = (1:ℂ) • plus S
    from plus_grade S)
  simp only [one_smul,star_sub,star_mul,LinearMap.star_eq_adjoint,
    adjoint_eq_of_isSymmetric D_isSymmetric] at h
  rw [Grade,neg_one_smul,minus,← neg_sub,h]

lemma vZero_grade (S : SetOfSites d L) : Grade 0 (vZeroTerm S) := by
  have hc := commute_D_of_local (localDecomposition_vZero_explicit.outside S)
    (localDecomposition_vZero_explicit.doublons S)
  rw [Grade,hc.eq,sub_self,zero_smul]

lemma bracket_neutral (S : SetOfSites d L) :
    Grade 0 (bracket plus minus S) := by
  simpa only [add_neg_cancel] using Grade.bracket plus_grade minus_grade S

lemma bracket_raises (S : SetOfSites d L) :
    Grade 1 (bracket plus vZeroTerm S) := by
  simpa only [add_zero] using Grade.bracket plus_grade vZero_grade S

lemma bracket_lowers (S : SetOfSites d L) :
    Grade (-1) (bracket minus vZeroTerm S) := by
  simpa only [add_zero] using Grade.bracket minus_grade vZero_grade S

end BeforeCut

end FixedU
