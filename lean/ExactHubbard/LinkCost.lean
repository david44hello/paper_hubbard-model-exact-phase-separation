-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CutShare
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U : ℝ} {x y : V d L}

def Clean (f : Ensemble d L) (A : SetOfSites d L) :=
  ∀ x ∈ border (d := d) A, count f x = 0

lemma clean_clear (hu : 0 < U) (A : SetOfSites d L) (f : Ensemble d L) :
    Clean ((clear A hu).applyTo f) A := by
  intro x hx
  rw [count_eq,Strip.empty_eq,Strip.double_eq,clear_value _ _ hx,Real.cos_pi_div_two]
  norm_num

lemma link_off (f : Ensemble d L) (U : ℝ) (x y : V d L)
    (h : ¬ (torusGraph d.toNat L).Adj x y) : link f U x y = 0 := ite_eq_right h

lemma singlet_bound (f : Ensemble d L) (x y : V d L) :
    |f.avg (singletOp x y)| ≤ 13 := (avg_norm f _).trans (Pair.singlet_size _ _)

lemma scale_link (hu : 0 < U) {f : Ensemble d L} {s : ℝ}
    (ha : (torusGraph d.toNat L).Adj x y)
    (h : s * (f.avg (bondHopD x y) + f.avg (emptyOp x) + f.avg (emptyOp y) -
      exchangeJ U * f.avg (singletOp x y)) ≤ 20 * exchangeJ U) :
    s * link f U x y ≤ 10 / polaronR d U ^ d.toNat := by
  rw [link_eq _ _ ha,← scaled_volume d hu]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (polaronR d U))]

lemma link_low (hu : 0 < U) (f : Ensemble d L)
    (hd : ∀ x, f.avg (doubleOp x) ≤ 2 * exchangeJ U)
    (ha : (torusGraph d.toNat L).Adj x y) : -link f U x y ≤ 10 / polaronR d U ^ d.toNat := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hh := kinetic f ha.ne
  rw [count_eq,count_eq] at hh
  rw [← neg_one_mul]
  exact scale_link hu ha (by linarith only [hh,hd x,hd y,hj,
    mul_le_mul_of_nonneg_left (abs_le.mp (singlet_bound f x y)).2 hj.le])

lemma link_high (hu : 0 < U) {f : Ensemble d L} {A : SetOfSites d L} (hc : Clean f A)
    (hx : x ∈ A) (hy : y ∉ A)
    (ha : (torusGraph d.toNat L).Adj x y) : link f U x y ≤ 10 / polaronR d U ^ d.toNat := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have h₁ := hc x (inside_border hx hy ha)
  have h₂ := hc y (by
    rw [← border_compl A]
    exact inside_border (Finset.mem_compl.mpr hy) (by simpa using hx) ha.symm)
  have hh := weighted f ha.ne 1 (-1)
  rw [h₁,h₂] at hh
  rw [count_eq] at h₁ h₂
  rw [← one_mul (link f U x y)]
  exact scale_link hu ha (by linarith only [hh,h₁,h₂,avg_double f x,avg_double f y,hj,
    mul_le_mul_of_nonneg_left (abs_le.mp (singlet_bound f x y)).1 hj.le])

end ExactHubbard.Join
