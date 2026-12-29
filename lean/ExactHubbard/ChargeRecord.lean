-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.InteriorTrace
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

variable {d : Dim} {L : ℕ} [NeZero L] {ι α : Type} [Fintype ι] [Fintype α]
  (A : SetOfSites d L)

def charges (α : Type) [Fintype α] : Finset ℤ :=
  (Finset.univ : Finset (Occupation d L × Finset α)).image
    (fun p => (p.2.card:ℤ) + signed (d := d) A p.1)

def split (u : ι → Occupation d L → Fock α)
    (i : ι × ↥(charges (d := d) A α)) (X : Occupation d L) : Fock α :=
  WithLp.toLp 2 fun Y =>
    if (Y.card:ℤ) + signed (d := d) A X = i.2.val then u i.1 X Y else 0

variable (u : ι → Occupation d L → Fock α)

omit [Fintype ι] in
lemma split_fixed :
    Fixed A (fun i => i.2.val) (split (d := d) A u) := by
  intro i X Y h
  exact of_not_not fun hn => h (by simp [split,hn])

lemma split_gram {X Y : Occupation d L} (h : signed (d := d) A X = signed (d := d) A Y) :
    gram (split (d := d) A u) X Y = gram u X Y := by
  rw [gram,gram,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [PiLp.inner_apply,split,h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Z _ => ?_
  let v : ↥(charges (d := d) A α) := ⟨(Z.card:ℤ) + signed (d := d) A Y,
    Finset.mem_image.mpr ⟨(Y,Z),Finset.mem_univ _,rfl⟩⟩
  rw [Finset.sum_eq_single v]
  · simp [v]
  · intro j _ hj
    have hn : (Z.card:ℤ) + signed (d := d) A Y ≠ j.val := fun he => hj (Subtype.ext he.symm)
    simp [hn]
  simp

lemma split_mass : mass (split (d := d) A u) = mass u := by
  rw [mass,mass,Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset ι))]
  refine Finset.sum_congr rfl fun X _ => ?_
  have h := split_gram A u (X := X) rfl
  rw [gram_diag,gram_diag] at h
  exact_mod_cast h

lemma split_eval {T : Op d L} (ht : LocalOn A T) :
    eval (d := d) T (gram (split (d := d) A u)) = eval (d := d) T (gram u) := by
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  by_cases hn : T (EuclideanSpace.single Y 1) X = 0
  · simp [hn]
  rw [split_gram A u (charge_entry ht hn)]

lemma split_presents {f : Ensemble d L} (h : Presents A f u) :
    Presents A f (split (d := d) A u) := by
  refine ⟨(split_mass A u).trans h.1,fun T ht => ?_⟩
  rw [split_eval A u ht,h.2 T ht]

end ExactHubbard.Coherent
