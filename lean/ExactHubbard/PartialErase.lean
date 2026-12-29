-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EraseAll
public import ExactHubbard.TwoSides
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {x : V d L} {A D : SetOfSites d L}

def removeList (l : List (V d L)) : Op d L :=
  (l.map (fun x => annihilate (x,(1:Fin 2)))).prod

lemma perm_sign {l l' : List (V d L)} (h : l.Perm l') (hn : l.Nodup) :
    removeList (d := d) l = removeList (d := d) l' ∨
    removeList (d := d) l = -removeList (d := d) l' := by
  induction h with
  | nil => exact Or.inl rfl
  | cons x _ ih =>
    rcases ih (List.nodup_cons.mp hn).2 with he|he
    · left
      simp only [removeList,List.map_cons,List.prod_cons]
      unfold removeList at he
      rw [he]
    · right
      unfold removeList at he ⊢
      simp only [List.map_cons,List.prod_cons,he,mul_neg]
  | swap x y l =>
    have hxy : (y,(1:Fin 2)) ≠ (x,1) := fun h =>
      (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl (Prod.mk.inj h).1))
    right
    rw [removeList,removeList,List.map_cons,List.map_cons,List.map_cons,List.map_cons,
      List.prod_cons,List.prod_cons,List.prod_cons,List.prod_cons,
      ← mul_assoc,← mul_assoc,annihilate_anticomm hxy,neg_mul]
  | trans h₁ _ ih₁ ih₂ =>
    obtain he|he := ih₁ hn <;> obtain hh|hh := ih₂ (h₁.nodup_iff.mp hn) <;> simp [he,hh]

lemma insert_down (hx : x ∉ D) (ψ : Vec d L) (W : Op d L) :
    expect W (removeList (d := d) (insert x D).toList ψ) =
      expect W (annihilate (x,1) (removeList (d := d) D.toList ψ)) := by
  have hp : (insert x D).toList.Perm (x :: D.toList) :=
    List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
      (List.nodup_cons.mpr ⟨by simpa using hx,D.nodup_toList⟩) (by simp)
  rcases perm_sign (d := d) hp (Finset.nodup_toList _) with he|he
  · rw [he]; rfl
  rw [he,LinearMap.neg_apply,expect,map_neg,inner_neg_left,inner_neg_right,neg_neg]
  rfl

def subsetVector (A D : SetOfSites d L) (ψ : Vec d L) :=
  weighted (d := d) (fun X => if A ∩ doublons (d := d) X = D then 1 else 0) ψ

def erase (A D : SetOfSites d L) (ψ : Vec d L) :=
  removeList (d := d) D.toList (subsetVector (d := d) A D ψ)

lemma whole (D : SetOfSites d L) (ψ : Vec d L) :
    erase (d := d) Finset.univ D ψ = Ensemble.eraseBranch (d := d) ψ D := by
  simp [erase,removeList,subsetVector,Ensemble.eraseBranch]

lemma commute_double (hx : x ∉ D) :
    Commute (doubleOp x) (removeList (d := d) D.toList) := by
  unfold removeList
  apply Commute.list_prod_right
  intro A hA
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hA
  have hyx : y ≠ x := fun e => hx (e ▸ Finset.mem_toList.mp hy)
  exact (Remove.outside_double x y (by simpa using hyx) 1).1

lemma pieces (hx : x ∉ A) (hd : D ⊆ A) (ψ : Vec d L) :
    subsetVector (d := d) (insert x A) D ψ = Remove.rest (d := d) x (subsetVector (d := d) A D ψ) ∧
    subsetVector (d := d) (insert x A) (insert x D) ψ =
      doubleOp x (subsetVector (d := d) A D ψ) := by
  have hxd : x ∉ D := fun h => hx (hd h)
  have eq (X : Occupation d L) : insert x A ∩ doublons (d := d) X =
      if x ∈ doublons (d := d) X then insert x (A ∩ doublons (d := d) X)
      else A ∩ doublons (d := d) X := by
    ext y
    by_cases he : y = x <;> by_cases h : x ∈ doublons (d := d) X <;> simp [he,h]
  have e (B : SetOfSites d L) : insert x (A ∩ B) = insert x D ↔ A ∩ B = D := by
    constructor
    · intro h
      simpa [hx,hxd] using congrArg (fun T : SetOfSites d L => T.erase x) h
    · exact fun h => by rw [h]
  have hn (B : SetOfSites d L) : insert x (A ∩ B) ≠ D :=
    fun h => hxd (h ▸ Finset.mem_insert_self _ _)
  have hn' (B : SetOfSites d L) : A ∩ B ≠ insert x D :=
    fun h => hx (Finset.mem_inter.mp (show x ∈ A ∩ B by rw [h]; simp)).1
  have entry (C B : SetOfSites d L) (X : Occupation d L) :
      subsetVector (d := d) C B ψ X =
        if C ∩ FixedU.doublons (d := d) X = B then ψ X else 0 := by
    by_cases h : C ∩ FixedU.doublons (d := d) X = B <;> simp [subsetVector,weighted,h]
  have dm (X : Occupation d L) : x ∈ FixedU.doublons (d := d) X ↔
      (x,0) ∈ X ∧ (x,1) ∈ X := by simp [FixedU.doublons]
  constructor <;> ext X
  · rw [Remove.rest,PiLp.sub_apply,double_apply (d := d)]
    simp only [entry,eq,dm]
    by_cases h : (x,0) ∈ X ∧ (x,1) ∈ X <;> simp [h,hn]
  · rw [double_apply (d := d)]
    simp only [entry,eq,dm]
    by_cases h : (x,0) ∈ X ∧ (x,1) ∈ X <;> simp [h,e,hn']

lemma erase_insert (hx : x ∉ A) (hd : D ⊆ A) (ψ : Vec d L) (W : Op d L) :
    erase (d := d) (insert x A) D ψ = Remove.rest (d := d) x (erase (d := d) A D ψ) ∧
    expect W (erase (d := d) (insert x A) (insert x D) ψ) =
      expect W (removeDown x (erase (d := d) A D ψ)) := by
  have hx' : x ∉ D := fun h => hx (hd h)
  have hcomm := LinearMap.congr_fun (commute_double (d := d) hx').eq
    (subsetVector (d := d) A D ψ)
  simp only [Module.End.mul_apply] at hcomm
  obtain ⟨h₁,h₂⟩ := pieces hx hd ψ
  constructor
  · rw [erase,h₁,Remove.rest,map_sub,Remove.rest,erase,hcomm]
  · rw [erase,h₂,insert_down hx',← hcomm]
    rfl

end ExactHubbard.Restore
