-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BondAction
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {x y : V d L}

def phase (X : Occupation d L) (x y : V d L) : ℂ :=
  -∑ σ : Fin 2, (coeff (d := d) X x y σ + coeff (d := d) X y x σ)

theorem hop_action (ψ : Vec d L) (h : x ≠ y) (X : Occupation d L) :
    bondHopD (d := d) x y ψ X = phase (d := d) X x y * ψ (exchanged (d := d) X x y) := by
  rw [bondHopD, pinch_entry, LinearMap.neg_apply, PiLp.neg_apply, end_sum_apply,
    phase, neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.add_apply,PiLp.add_apply,add_mul,one_move X h σ ψ]
  congr 1
  have he := one_move X h.symm σ ψ
  rw [Finset.pair_comm y x,exchange_symm] at he
  exact he

omit [NeZero L] in
lemma occupancy_pair (X : Occupation d L) (x : V d L) :
    occupancy (d := d) X x = (if (x,0) ∈ X then 1 else 0) + (if (x,1) ∈ X then 1 else 0) := by
  have hx : (occupancy (d := d) X x : ℝ) =
      ∑ σ : Fin 2, if (x,σ) ∈ X then (1:ℝ) else 0 := by rw [occupancy,Finset.sum_boole]
  rw [Fin.sum_univ_two] at hx
  split_ifs at hx ⊢ <;> norm_cast at *

def moves (X : Occupation d L) (x y : V d L) : Prop :=
  occupancy (d := d) X x ≠ 1 ∧ occupancy (d := d) X y = 1

instance (X : Occupation d L) (x y : V d L) : Decidable (moves (d := d) X x y) := by
  unfold moves; infer_instance

/-- A hop that preserves doublon number exchanges one defect and one
single electron. Each such transition has unit magnitude. -/
lemma phase_norm (X : Occupation d L) (x y : V d L) :
    ‖phase (d := d) X x y‖ =
      (if moves (d := d) X x y then (1:ℝ) else 0) +
      (if moves (d := d) X y x then (1:ℝ) else 0) := by
  rw [phase,Fin.sum_univ_two,norm_neg]
  simp only [moves,occupancy_pair,coeff,sub_zero,sub_self]
  by_cases hx : (x,0) ∈ X <;> by_cases hy : (y,0) ∈ X <;>
    by_cases hx' : (x,1) ∈ X <;> by_cases hy' : (y,1) ∈ X <;>
    norm_num [hx,hy,hx',hy',Complex.norm_real,Real.norm_eq_abs,abs_hopAmp_eq_one]

omit [NeZero L] in
lemma swapped_count (X : Occupation d L) (x y a : V d L) :
    occupancy (d := d) (exchanged (d := d) X x y) a =
      occupancy (d := d) X (Equiv.swap x y a) := by
  simp only [occupancy_pair,exchange_mem]

lemma phase_swap (X : Occupation d L) (x y : V d L) :
    ‖phase (d := d) (exchanged (d := d) X x y) x y‖ = ‖phase (d := d) X x y‖ := by
  simp only [phase_norm,moves,swapped_count,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [add_comm]

end ExactHubbard
