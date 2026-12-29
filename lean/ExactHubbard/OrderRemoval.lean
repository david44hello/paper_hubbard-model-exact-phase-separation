-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FermionOrder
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P X : Finset ι} {a : ι}

def sew (P : Finset ι) (F : Finset ι → Finset ι → ℂ) : Fock ι :=
  cross P (orderSign P) F ∅

def eraseModes (l : List ι) := (l.map annihilate).prod

lemma sew_left (ha : a ∈ P) (F : Finset ι → Finset ι → ℂ) :
    annihilate a (sew P F) =
      sew P (fun X Y => annihilate a (WithLp.toLp 2 (fun Z => F Z Y)) X) := by
  ext X
  simp only [sew,vacuum_cross,annihilate_apply]
  by_cases hx : a ∈ X
  · simp [hx,ha]
  have h₁ : insert a X ∩ P = insert a (X ∩ P) := by ext; simp; grind
  have h₂ : insert a X \ P = X \ P := by ext; simp; grind
  rw [ite_eq_right hx,h₁,h₂,ite_eq_right
    (fun h => hx (Finset.mem_inter.mp h).1),← mul_assoc,← Complex.ofReal_mul,order_left ha hx]
  simp [mul_assoc]

lemma sew_right (ha : a ∉ P) (F : Finset ι → Finset ι → ℂ) :
    annihilate a (sew P F) =
      sew P (fun X Y => (-1:ℂ)^X.card * annihilate a (WithLp.toLp 2 (F X)) Y) := by
  ext X
  simp only [sew,vacuum_cross,annihilate_apply]
  by_cases hx : a ∈ X
  · simp [hx,ha]
  have h₁ : insert a X ∩ P = X ∩ P := by ext; simp; grind
  have h₂ : insert a X \ P = insert a (X \ P) := by ext; simp; grind
  rw [ite_eq_right hx,h₁,h₂,ite_eq_right
    (fun h => hx (Finset.mem_sdiff.mp h).1),← mul_assoc,← Complex.ofReal_mul,order_right ha hx]
  simp [mul_assoc]

lemma sew_left_many (l : List ι) (hl : ∀ a ∈ l, a ∈ P) (F : Finset ι → Finset ι → ℂ) :
    eraseModes l (sew P F) =
      sew P (fun X Y => eraseModes l (WithLp.toLp 2 (fun Z => F Z Y)) X) := by
  induction l with
  | nil => simp [eraseModes]
  | cons a l ih =>
    have he : eraseModes (a :: l) = annihilate a * eraseModes l := by simp [eraseModes]
    rw [he,Module.End.mul_apply,ih (fun b hb => hl b (.tail _ hb)),sew_left (hl a (.head _))]
    rfl

lemma sew_right_many (l : List ι) (hl : ∀ a ∈ l, a ∉ P) (F : Finset ι → Finset ι → ℂ) :
    eraseModes l (sew P F) = sew P (fun X Y =>
      (-1:ℂ)^(X.card*l.length) * eraseModes l (WithLp.toLp 2 (F X)) Y) := by
  induction l with
  | nil => simp [eraseModes]
  | cons a l ih =>
    have he : eraseModes (a :: l) = annihilate a * eraseModes l := by simp [eraseModes]
    rw [he,Module.End.mul_apply,ih (fun b hb => hl b (.tail _ hb)),sew_right (hl a (.head _))]
    congr 1
    funext X Y
    simp only [Module.End.mul_apply,annihilate_apply,List.length_cons,Nat.mul_add,Nat.mul_one,pow_add]
    split <;> ring

end ExactHubbard.Coherent
