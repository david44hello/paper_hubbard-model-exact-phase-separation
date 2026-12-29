-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TranslateSigns
public import ExactHubbard.RecordedRemoval
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open FixedU.Spin Restore Join
variable {d : Dim} {L n : ℕ} [NeZero L] {t : V d L}
  {g : TJConf (V d L) → ℝ} {u : Occupation d L → ℝ} {f : Ensemble d L}
  {r : Recorded d L n}

abbrev canonical (t : V d L) := permuteSign (shiftO (d := d) t)

def moved (f : Ensemble d L) (t : V d L) : Ensemble d L where
  n := f.n
  v i := pull (shiftO (d := d) t) (canonical (d := d) t) (f.v i)
  unit := by simp only [canonical,pull_norm (permute_valid _),f.unit]

def movedRecord (r : Recorded d L n) (hu : shiftSigns (d := d) t u) : Recorded d L n where
  ψ i := pull (shiftO (d := d) t) u (r.ψ i)
  projected i := by
    intro X hX
    have hn : ¬NoDouble (X.map (shiftO (d := d) t).toEmbedding) := by
      intro hd
      apply hX
      intro x h
      exact hd (t+x) ⟨Finset.mem_map_of_mem _ h.1, Finset.mem_map_of_mem _ h.2⟩
    rw [pull_apply,r.projected i _ hn,mul_zero]
  unit := by simp only [pull_norm hu,r.unit]

lemma move_doubles (t : V d L) (X : Occupation d L) :
    FixedU.doublons (d := d) (X.map (shiftO (d := d) t).toEmbedding) =
      shiftS (d := d) t (FixedU.doublons (d := d) X) := by
  ext y
  obtain ⟨x,rfl⟩ := (Equiv.addLeft t).surjective y
  have he (i : Fin 2) : ((Equiv.addLeft t) x,i) ∈ X.map (shiftO (d := d) t).toEmbedding ↔
      (x,i) ∈ X := by
    change (shiftO (d := d) t (x,i)) ∈ _ ↔ _
    simp
  change _ ↔ _ ∈ (FixedU.doublons (d := d) X).map (Equiv.addLeft t).toEmbedding
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply]
  simp only [FixedU.doublons,Finset.mem_filter,Finset.mem_univ,he]

lemma move_subset (t : V d L) (D : SetOfSites d L) (ψ : Vec d L) :
    subsetVector (d := d) Finset.univ D (pull (shiftO (d := d) t) (canonical t) ψ) =
      pull (shiftO (d := d) t) (canonical t)
        (subsetVector (d := d) Finset.univ (shiftS (d := d) t D) ψ) := by
  ext X
  rw [subset_entry,pull_apply,pull_apply,subset_entry,move_doubles]
  simp only [Finset.univ_inter,Equiv.apply_eq_iff_eq,mul_ite,mul_zero]

lemma move_list (t : V d L) (l : List (V d L)) (ψ : Vec d L) :
    removeList (d := d) l (pull (shiftO (d := d) t) (canonical t) ψ) =
      pull (shiftO (d := d) t) (canonical t)
        (removeList (d := d) (l.map (Equiv.addLeft t)) ψ) := by
  induction l with
  | nil => simp [removeList]
  | cons a l ih =>
    simp only [List.map_cons,removeList,List.prod_cons,Module.End.mul_apply] at ih ⊢
    rw [ih,pull_annihilate]
    rfl

lemma move_erase (t : V d L) (D : SetOfSites d L) (ψ : Vec d L) :
    let X := Ensemble.eraseBranch (d := d) (pull (shiftO (d := d) t) (canonical t) ψ) D
    let Y := pull (shiftO (d := d) t) (canonical t)
      (Ensemble.eraseBranch (d := d) ψ (shiftS (d := d) t D))
    X = Y ∨ X = -Y := by
  have hp : (shiftS (d := d) t D).toList.Perm (D.toList.map (Equiv.addLeft t)) :=
    List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
      (D.nodup_toList.map (Equiv.addLeft t).injective) (by
        ext x; simp only [Finset.mem_toList,List.mem_toFinset,List.mem_map]
        change x ∈ D.map (Equiv.addLeft t).toEmbedding ↔ _
        simp only [Finset.mem_map,Equiv.toEmbedding_apply,Finset.mem_toList])
  dsimp only
  rw [← whole,← whole,erase,erase,move_subset,move_list]
  rcases perm_sign (d := d) hp (Finset.nodup_toList _) with h|h
  · left; rw [h]
  right
  rw [h,LinearMap.neg_apply]
  ext X
  simp [pull]

end ExactHubbard.Coherent
