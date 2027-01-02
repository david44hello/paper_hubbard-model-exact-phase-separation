-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Strip
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U μ B : ℝ}

lemma sine_loss (a : ℝ) : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by
  linarith only [Real.sin_sq_add_cos_sq a]

lemma bond_numbers {a b H E F D G P Q J K u v : ℝ}
    (hk : 0 ≤ K) (hj : 0 < J) (hkj : K*J ≤ 1)
    (hu : u = E+D) (hv : v = F+G) (hn : 0 ≤ u+v)
    (hg : K*(a-b)^2 ≤ 16) (hp : |Q-P| ≤ 26*(u+v))
    (hh : (Real.cos a * Real.cos b - 1) * H ≤ Real.sin a^2 * u + Real.sin b^2 * v +
      (a-b)^2/2 * (u+v)) :
    K/2 * (Real.cos a * Real.cos b * H + Real.cos a^2 * E + Real.cos b^2 * F - J*Q) ≤
      K/2 * (H+E+F-J*P) + (K/2*Real.sin a^2*D + 17*u) + (K/2*Real.sin b^2*G + 17*v) := by
  have hs := (mul_le_mul_of_nonneg_left (abs_le.mp hp).1 (mul_nonneg hk hj.le))
  have ht := mul_le_mul_of_nonneg_right hkj hn
  have h₁ := mul_le_mul_of_nonneg_left hh hk
  have h₂ := mul_le_mul_of_nonneg_right hg hn
  rw [sine_loss a,sine_loss b]
  rw [hu,hv] at h₁ h₂ hs ht ⊢
  linarith only [hs,ht,h₁,h₂]

namespace Strip
variable (T : Strip d L U) (f : Ensemble d L)

def debit (x : V d L) := T.saved f x + 17*T.fee f x
lemma debit_nn (x : V d L) : 0 ≤ T.debit f x :=
  add_nonneg (T.saved_nn f x) (mul_nonneg (by norm_num) (T.fee_nn f x))

lemma link_change (hu : 0 < U) (hr : 1 ≤ polaronR d U)
    {x y : V d L} (h : (torusGraph d.toNat L).Adj x y) :
    link (T.applyTo f) U x y ≤ link f U x y + T.debit f x + T.debit f y := by
  have hne := h.ne
  by_cases he : x ∈ T.S ∨ y ∈ T.S
  · have hx : x ∈ T.B := he.elim (fun hx => T.sub hx) (fun hy => T.near _ hy _ h.symm)
    have hy : y ∈ T.B := he.elim (fun hx => T.near _ hx _ h) (fun hy => T.sub hy)
    have h₁ : T.fee f x = count f x := ite_eq_left hx
    have h₂ : T.fee f y = count f y := ite_eq_left hy
    have hs := T.spin_le f hne
    rw [h₁,h₂] at hs
    have hh := bond_numbers (sq_nonneg (polaronR d U))
      (show 0 < exchangeJ U by unfold exchangeJ; positivity) (exchange_scale d hu hr)
      (count_eq f x) (count_eq f y) (add_nonneg (count_nonneg f x) (count_nonneg f y))
      (T.gradient x y h) hs (hop_loss f hne _ _)
    rw [link_eq _ _ h,link_eq _ _ h,T.hop_eq f hne,T.empty_eq,T.empty_eq,
      debit,debit,h₁,h₂]
    have hp := add_nonneg (T.saved_nn f x) (T.saved_nn f y)
    unfold saved at hp ⊢
    linarith only [hh,hp]
  · have hh : (T.applyTo f).avg (bondEnergy U x y) = f.avg (bondEnergy U x y) := by
      have hsub : ∀ z ∈ T.S.toList, z ∉ ({x,y} : SetOfSites d L) := by
        simp only [Finset.mem_toList,Finset.mem_insert,Finset.mem_singleton]
        rintro z hz (rfl|rfl) <;> tauto
      have h₁ := run_outside T.θ f T.S.toList (outsideCommute_bondHopD x y) hsub
      have h₂ := run_outside T.θ f T.S.toList (Remove.outside_pair x y) hsub
      rw [bondEnergy,avg_sub,avg_sub,avg_add,avg_add,avg_add,avg_add,avg_real,avg_real,
        T.empty_eq,T.empty_eq,T.zero _ (not_or.mp he).1,T.zero _ (not_or.mp he).2]
      simp [applyTo,h₁,h₂]
    rw [link,link,ite_eq_left h,ite_eq_left h,hh]
    exact le_trans (le_add_of_nonneg_right (T.debit_nn f x)) (le_add_of_nonneg_right (T.debit_nn f y))

end Strip

end ExactHubbard.Join
