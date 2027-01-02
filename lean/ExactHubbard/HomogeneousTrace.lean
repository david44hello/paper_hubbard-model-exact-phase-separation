-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerFill
public import ExactHubbard.ExteriorMap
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

variable {d : Dim} {L : ℕ} [NeZero L]
    {α β γ δ ι κ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype ι] [Fintype κ]
    {W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Fock γ}
    {q : ι → ℤ} {A B S : SetOfSites d L}
    {u : ι → Occupation d L → Fock α} {v : κ → Occupation d L → Fock β}
    {g : Occupation d L → ℝ} {T : Op d L}
variable {ζ : Type} [Fintype ζ] {g' : Occupation d L → ℝ}

open Join Leaf

def assemble (A B : SetOfSites d L) (g g' : Occupation d L → ℝ)
    (W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (D : LayerMap (A ∪ B) δ ζ) (u : ι → Occupation d L → Fock α)
    (v : κ → Occupation d L → Fock β) :=
  D.insertLayer g' (vector A B g W w (fun i => i.2.val) (split (d := d) A u) v)

def tested {J : Type} [Fintype J] (T : Op d L) (F : J → Vec d L) :=
  ∑ j, expect T (F j)

lemma tested_left (hg : Order A g) (hg' : Order (A ∪ B) g') (hW : Wᴴ * W = 1)
    (hw : ‖w‖ = 1) (D : LayerMap (A ∪ B) δ ζ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β) (ht : LocalOn A T) :
    tested (d := d) T (assemble A B g g' W w D u v) = mass v * (eval (d := d) T (gram u)).re := by
  rw [tested,assemble,D.inserted_mean hg' _ Finset.subset_union_left ht]
  have he := congrArg Complex.re (vector_left hW hw (split_fixed A u) hg B v ht)
  rw [split_eval A u ht,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,mul_comm _ (mass v),Complex.re_sum] at he
  exact he

lemma tested_right (hg : Order A g) (hg' : Order (A ∪ B) g') (hd : Disjoint A B)
    (hW : Wᴴ * W = 1) (hw : ‖w‖ = 1) (D : LayerMap (A ∪ B) δ ζ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β) (ht : LocalOn B T) :
    tested (d := d) T (assemble A B g g' W w D u v) = mass u * (eval (d := d) T (gram v)).re := by
  rw [tested,assemble,D.inserted_mean hg' _ Finset.subset_union_right ht]
  have he := congrArg Complex.re (vector_right hW hw (split_fixed A u) hg v hd ht)
  rw [split_mass,Complex.re_ofReal_mul,Complex.re_sum] at he
  exact he

lemma assembled_unit (hg : Order A g) (hg' : Order (A ∪ B) g') (hW : Wᴴ * W = 1)
    (hw : ‖w‖ = 1) (D : LayerMap (A ∪ B) δ ζ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β) :
    (∑ j, ‖assemble A B g g' W w D u v j‖^2) = mass u * mass v := by
  have h := tested_left hg hg' hW hw D u v (T := 1) .one
  rw [eval_id,mul_comm] at h
  simpa only [tested,expect_one (d := d)] using h

lemma assembled_single (A B : SetOfSites d L) (g g' : Occupation d L → ℝ)
    (W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ) (D : LayerMap (A ∪ B) δ ζ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β)
    (x : V d L) (hx : x ∉ A ∪ B) :
    tested (d := d) (doubleOp x) (assemble A B g g' W w D u v) = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [expect,assemble,LayerMap.insertLayer,D.double_zero _ _ _ _ hx]
  simp

end ExactHubbard.Coherent
