-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectedTrial
public import ExactHubbard.SplitSupport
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L] {A B D E : SetOfSites d L}

abbrev Tri (d : Dim) (L : ℕ) [NeZero L] :=
  Occupation d L → Occupation d L → Occupation d L → ℂ

def triple (A B : SetOfSites d L) (F : Tri d L) : Vec d L :=
  sew (Swap.sites (d := d) (A ∪ B)) fun W Z =>
    sew (Swap.sites (d := d) A) (fun X Y => F X Y Z) W

def graded (A B : SetOfSites d L) (q : ℤ) (F : Tri d L) : Tri d L :=
  fun X Y Z => phase ((q+signed (d := d) A X)*pairsAt (d := d) B Y) * F X Y Z

def secondBranch (B D : SetOfSites d L) (F : Tri d L) : Tri d L :=
  fun X Y Z => erase (d := d) B D (WithLp.toLp 2 fun Y' => F X Y' Z) Y

def firstBranch (A E : SetOfSites d L) (F : Tri d L) : Tri d L :=
  fun X Y Z => erase (d := d) A E (WithLp.toLp 2 fun X' => F X' Y Z) X

lemma triple_left (hE : E ⊆ A) (B : SetOfSites d L) (F : Tri d L) :
    erase (d := d) A E (triple A B F) =
      triple A B (firstBranch A E F) := by
  rw [triple,erase_left Finset.subset_union_left hE,triple]
  congr 1
  funext W Z
  exact congrArg (fun v : Vec d L => v W)
    (erase_left (Finset.Subset.refl A) hE (fun X Y => F X Y Z))

lemma triple_right (h : Disjoint A B) (hd : D ⊆ B) (q : ℤ) (F : Tri d L) :
    erase (d := d) B D (triple A B (graded A B q F)) =
      phase ((q+A.card)*D.card) • triple A B (secondBranch B D F) := by
  rw [triple,erase_left Finset.subset_union_right hd,triple]
  ext X
  rw [sew,vacuum_cross,PiLp.smul_apply,smul_eq_mul]
  conv_rhs => rw [sew,vacuum_cross]
  let W := X ∩ Swap.sites (d := d) (A ∪ B)
  let Z := X \ Swap.sites (d := d) (A ∪ B)
  have he := congrArg (fun v : Vec d L => v W) (erase_right h hd q
    (fun x y => F x y Z))
  simp only [PiLp.smul_apply,smul_eq_mul] at he
  rw [mul_left_comm (phase _)]
  exact congrArg (fun w => (orderSign (Swap.sites (d := d) (A ∪ B)) X:ℂ) * w) he

lemma erase_smul (B D : SetOfSites d L) (c : ℂ) (ψ : Vec d L) :
    erase (d := d) B D (c • ψ) = c • erase (d := d) B D ψ := by
  have hs : subsetVector (d := d) B D (c • ψ) = c • subsetVector (d := d) B D ψ := by
    ext X; simp only [subset_entry,PiLp.smul_apply,smul_eq_mul]
    split <;> simp
  rw [erase,erase,hs,map_smul]

theorem projected_triple (h : Disjoint A B) (hd : D ⊆ B) (hE : E ⊆ A)
    (q : ℤ) (F : Tri d L) (T : Op d L) :
    expect T (erase (d := d) A E (erase (d := d) B D (triple A B (graded A B q F)))) =
      expect T (triple A B (firstBranch A E (secondBranch B D F))) := by
  rw [triple_right h hd,erase_smul,phase_expect,triple_left hE]

end ExactHubbard.Coherent
