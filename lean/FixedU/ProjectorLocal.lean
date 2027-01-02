-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LocalBracket
public import FixedU.SpectralInverse
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L} {X : Op d L}

lemma count_insert (x : V d L) (hx : x ∉ S) (Y : Occupation d L) :
    (insert x S ∩ doublons (d := d) Y).card =
    (S ∩ doublons (d := d) Y).card + if (x,0) ∈ Y ∧ (x,1) ∈ Y then 1 else 0 := by
  by_cases h : (x,0) ∈ Y ∧ (x,1) ∈ Y
  · have he : insert x S ∩ doublons (d := d) Y = insert x (S ∩ doublons (d := d) Y) := by
      ext y
      by_cases hy : y = x <;> simp [hy,doublons,h]
    rw [he,Finset.card_insert_of_notMem (by simp [hx]),ite_eq_left h]
  · have he : insert x S ∩ doublons (d := d) Y = S ∩ doublons (d := d) Y := by
      ext y
      by_cases hy : y = x <;> simp [hy,doublons,h]
    rw [he,ite_eq_right h,add_zero]

lemma projection_insert (x : V d L) (hx : x ∉ S) (k : ℕ) :
    localDoublonProj (d := d) (insert x S) k =
      (1 - doubleOp x) * localDoublonProj S k +
      doubleOp x * (if k = 0 then 0 else localDoublonProj S (k-1)) := by
  apply LinearMap.ext
  intro φ
  ext Y
  rw [localDoublonProj_apply,count_insert x hx,LinearMap.add_apply,PiLp.add_apply,
    Module.End.mul_apply,Module.End.mul_apply,LinearMap.sub_apply,PiLp.sub_apply,
    Module.End.one_apply,double_apply,double_apply,localDoublonProj_apply]
  by_cases h : (x,0) ∈ Y ∧ (x,1) ∈ Y
  · cases k with
    | zero => simp [h]
    | succ j => simp [h,localDoublonProj_apply]
  · simp [h]

theorem LocalOn.doublonProj (S : SetOfSites d L) (k : ℕ) :
    LocalOn S (localDoublonProj (d := d) S k) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    have he : localDoublonProj (d := d) (∅ : SetOfSites d L) k =
        if k = 0 then 1 else 0 := by
      apply LinearMap.ext
      intro φ
      ext Y
      by_cases hk : k = 0 <;> simp [localDoublonProj_apply,hk,eq_comm]
    rw [he]
    split
    · exact .one
    · exact .zero
  | @insert x T hx ih =>
    rw [projection_insert x hx]
    have hx' := Finset.mem_insert_self x T
    have hd : LocalOn (insert x T) (doubleOp x) := .mul (.gen hx' hx') (.gen hx' hx')
    refine .add (.mul (.sub .one hd) ((ih k).mono (Finset.subset_insert x T))) (.mul hd ?_)
    split
    · exact .zero
    · exact (ih (k-1)).mono (Finset.subset_insert x T)

lemma LocalOn.pinch (h : LocalOn S X) : LocalOn S (pinchDoublons S X) :=
  .finset_sum _ _ fun i _ => .mul (.mul (.doublonProj S i) h) (.doublonProj S i)

lemma LocalOn.inverse (h : LocalOn S X) : LocalOn S (BeforeCut.inverseD S X) :=
  .finset_sum _ _ fun i _ => .finset_sum _ _ fun j _ =>
    .smul _ (.mul (.mul (.doublonProj S i) h) (.doublonProj S j))

def operatorSpace (S : SetOfSites d L) : Submodule ℂ (Vec d L →L[ℂ] Vec d L) where
  carrier := {T | LocalOn S T.toLinearMap}
  zero_mem' := .zero
  add_mem' := fun ha hb => LocalOn.add ha hb
  smul_mem' := fun c _ h => LocalOn.smul c h

lemma LocalOn.hasSum {ι : Type} {A : ι → Op d L} (h : ∀ i, LocalOn S (A i))
    (hs : HasSum (fun i => LinearMap.toContinuousLinearMap (A i))
      (LinearMap.toContinuousLinearMap X)) : LocalOn S X := by
  let P := operatorSpace (d := d) S
  have hc : IsClosed (P : Set (Vec d L →L[ℂ] Vec d L)) := P.closed_of_finiteDimensional
  exact hc.mem_of_tendsto hs (Eventually.of_forall fun T =>
    P.sum_mem (fun i _ => show LinearMap.toContinuousLinearMap (A i) ∈ P from h i))

end FixedU
