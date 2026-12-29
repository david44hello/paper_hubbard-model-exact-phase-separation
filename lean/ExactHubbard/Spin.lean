-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BondCost
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

def numberOnly (β : Occupation d L → ℝ) : Prop :=
  ∀ X Y, (∀ x, occupancy (d := d) X x = occupancy (d := d) Y x) → β X = β Y

def maskOp (β : Occupation d L → ℝ) : Op d L := (diagOp β).toLinearMap

omit [NeZero L] in
lemma spin_preserves (X : Occupation d L) (x : V d L) (σ τ : Fin 2)
    (ha : (x,σ) ∈ X) (hb : (x,τ) ∉ X) (y : V d L) :
    occupancy (d := d) (hopTo (x,τ) (x,σ) X) y = occupancy (d := d) X y := by
  rw [occupancy_pair,occupancy_pair]
  by_cases h : y = x
  · subst y
    have hn : σ ≠ τ := fun he => hb (he ▸ ha)
    fin_cases σ <;> fin_cases τ <;> simp_all [hopTo]
  · simp [hopTo,h]

variable {β : Occupation d L → ℝ}

lemma spin_commutes (hn : numberOnly (d := d) β) (x : V d L) (σ τ : Fin 2) :
    Commute (create (x,σ) * annihilate (x,τ)) (maskOp (d := d) β) := by
  unfold Commute SemiconjBy
  ext ψ X
  rw [Module.End.mul_apply,Module.End.mul_apply (maskOp (d := d) β)]
  change (create (x,σ) * annihilate (x,τ)) (weighted (d := d) β ψ) X =
    (β X : ℂ) * ((create (x,σ) * annihilate (x,τ)) ψ X)
  by_cases h : σ = τ
  · subst τ
    rw [create_annihilate_self_apply, create_annihilate_self_apply]
    split <;> simp [weighted]
  have he : (x,σ) ≠ (x,τ) := by simp [h]
  rw [create_annihilate_apply he,create_annihilate_apply he]
  split
  · rename_i ha
    have hc := hn _ X (spin_preserves X x σ τ ha.1 ha.2)
    simp only [weighted,WithLp.ofLp_toLp,hc]
    ring
  · simp

lemma number_commutes (hn : numberOnly (d := d) β) (x : V d L) :
    Commute (siteNumber x) (maskOp (d := d) β) :=
  Commute.sum_left _ _ _ fun σ _ => spin_commutes hn x σ σ

lemma empty_commutes (hn : numberOnly (d := d) β) (x : V d L) :
    Commute (emptyOp x) (maskOp (d := d) β) := by
  unfold emptyOp
  exact ((Commute.one_left _).sub_left (spin_commutes hn x 0 0)).mul_left
    ((Commute.one_left _).sub_left (spin_commutes hn x 1 1))

lemma double_commutes (hn : numberOnly (d := d) β) (x : V d L) :
    Commute (doubleOp x) (maskOp (d := d) β) :=
  (spin_commutes hn x 0 0).mul_left (spin_commutes hn x 1 1)

lemma single_commutes (hn : numberOnly (d := d) β) (x : V d L) :
    Commute (singleOp x) (maskOp (d := d) β) := by
  unfold singleOp
  rw [show (2:Op d L) = 1 + 1 by norm_num]
  exact (number_commutes hn x).mul_left
    (((Commute.one_left _).add_left (Commute.one_left _)).sub_left (number_commutes hn x))

lemma pauli_commutes (hn : numberOnly (d := d) β) (x : V d L) (a : Fin 3) :
    Commute (spinOp a x) (maskOp (d := d) β) := by
  unfold spinOp
  exact Commute.sum_left _ _ _ fun σ _ => Commute.sum_left _ _ _ fun τ _ =>
    (spin_commutes hn x σ τ).smul_left _

lemma singlet_commutes (hn : numberOnly (d := d) β) (x y : V d L) :
    Commute (singletOp x y) (maskOp (d := d) β) := by
  unfold singletOp
  exact (((single_commutes hn x).mul_left (single_commutes hn y)).smul_left _).sub_left
    (Commute.sum_left _ _ _ fun a _ => (pauli_commutes hn x a).mul_left (pauli_commutes hn y a))

end ExactHubbard
