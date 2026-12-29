-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemovalBonds
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys Finset
namespace Remove
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Interaction d} {U C₀ ε : ℝ}
variable {x : V d L} {ψ : Vec d L}

lemma short_moment (hA : Z.BoundsAt U C₀ ε L) (hj : 0 < exchangeJ U)
    (hc : 0 ≤ C₀) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (restrict Z.short L S) else 0) ≤
      shortFactor d C₀ * exchangeJ U := by
  let B := twoStep (torusGraph d.toNat L) x
  have hB := two_step_card (torusGraph d.toNat L) (torus_degree_cap d L) x
  have hC := mul_nonneg hc hj.le
  calc
    _ ≤ ∑ S : SetOfSites d L, if S ∈ B.powerset then C₀*exchangeJ U else 0 := by
      refine sum_le_sum fun S _ => ?_
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        split
        · exact (hA.2.2.1 S).2.1
        · rename_i hf
          have hz : restrict Z.short L S = 0 := by
            by_contra hne
            exact hf (mem_powerset.mpr (connected_small _ (le_of_not_gt (fun h => hne ((hA.2.2.1 S).1 h))) ((hA.1.1 S).1 hne) hx))
          simp [hz,onorm]
      · simp only [ite_eq_right hx]
        split <;> [exact hC; exact le_rfl]
    _ = (2:ℝ)^B.card * (C₀*exchangeJ U) := by
      have eq : univ.filter (fun S : SetOfSites d L => S ∈ B.powerset) = B.powerset := by
        ext S; simp only [mem_filter,mem_univ,true_and]
      rw [← sum_filter, eq, sum_const,card_powerset,nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ _ := by
      unfold shortFactor
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hB) hC

lemma long_moment (hA : Z.BoundsAt U C₀ ε L) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (restrict Z.tail L S) else 0) ≤
      ε * exchangeJ U := by
  apply le_trans _ (hA.2.2.2 x)
  apply sum_le_sum
  intro S _
  split
  · rename_i hx
    have hi : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
    apply le_mul_of_one_le_left (onorm_nonneg _)
    exact (one_le_pow₀ hi).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact le_rfl

lemma short_cost (hA : Z.BoundsAt U C₀ ε L) (hj : 0 < exchangeJ U)
    (hc : 0 ≤ C₀) (hp : Peak (d := d) x ψ) :
    changeAt (d := d) x ψ (∑ S, restrict Z.short L S) ≤
      shortFactor d C₀ * exchangeJ U * (12 * expect (doubleOp x) ψ) := by
  rw [change_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right (short_moment hA hj hc x)
    (mul_nonneg (by norm_num) (doubleOp_expect_nonneg _ _)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun S _ => ?_
  split
  · rename_i hx
    by_cases hs : S.card ≤ 3
    · have hproj := (commute_localDoublons_iff _ _).mp (hA.2.2.1 S).2.2.1 0
      apply (conserving_bound _ _ hproj hx ψ).trans
      have hcard : (S.card : ℝ) ≤ 3 := by exact_mod_cast hs
      have hh := (peak_sum hp S).trans (mul_le_mul_of_nonneg_right hcard
        (doubleOp_expect_nonneg x ψ))
      linarith only [mul_le_mul_of_nonneg_left hh (onorm_nonneg (restrict Z.short L S))]
    · rw [(hA.2.2.1 S).1 (lt_of_not_ge hs),change_zero]
      simp [onorm]
  · rename_i hx
    rw [change_outside x ψ (hA.1.1 S).2.1 hx,zero_mul]

lemma long_cost (hA : Z.BoundsAt U C₀ ε L) (x : V d L) (hn : ‖ψ‖ = 1) :
    changeAt (d := d) x ψ (∑ S, restrict Z.tail L S) ≤
      ε * exchangeJ U * (2 * expect (doubleOp x) ψ + 2 * ‖doubleOp x ψ‖) := by
  rw [change_sum]
  have h0 := doubleOp_expect_nonneg x ψ
  apply le_trans _ (mul_le_mul_of_nonneg_right (long_moment hA x) (by positivity))
  rw [Finset.sum_mul]
  refine sum_le_sum fun S _ => ?_
  split
  · exact tail_bound _ _ _ hn
  · rename_i hx
    rw [change_outside x ψ (hA.2.1.1 S).2.1 hx,zero_mul]

def expense (x : V d L) (a : ℝ) (y z : V d L) : ℝ :=
  if x = y ∧ (torusGraph d.toNat L).Adj y z then a else 0

lemma expense_sum (x : V d L) {a : ℝ} (ha : 0 ≤ a) :
    (∑ y, ∑ z, expense (d := d) x a y z) ≤ (2*d.toNat:ℝ)*a := by
  let G := torusGraph d.toNat L
  rw [Finset.sum_eq_single x]
  · have hcard : ((G.neighborFinset x).card : ℝ) ≤ 2*d.toNat := by
      exact_mod_cast torus_degree_cap d L x
    apply le_trans _ (mul_le_mul_of_nonneg_right hcard ha)
    simp only [expense,true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have he : (Finset.univ.filter fun z => (torusGraph d.toNat L).Adj x z) = G.neighborFinset x := by
      ext; simp [G]
    rw [he]
  · intro y _ hy
    simp [expense,Ne.symm hy]
  · simp

lemma bonds_cost (hu : 4 ≤ U) (hp : Peak (d := d) x ψ) :
    changeAt (d := d) x ψ (((1:ℂ)/2) •
      (∑ y : V d L, ∑ z : V d L, if (torusGraph d.toNat L).Adj y z then
        bondEnergy (d := d) U y z else 0)) ≤ (2*d.toNat:ℝ)*(136 * expect (doubleOp x) ψ) := by
  let a := 136 * expect (doubleOp x) ψ
  have ha : 0 ≤ a := mul_nonneg (by norm_num) (doubleOp_expect_nonneg x ψ)
  have h (y z : V d L) : changeAt (d := d) x ψ (if (torusGraph d.toNat L).Adj y z then
        bondEnergy (d := d) U y z else 0) ≤ expense (d := d) x a y z + expense (d := d) x a z y := by
    unfold expense
    split
    · rename_i he
      apply (edge_change hu hp y z).trans
      simp only [he,he.symm,and_true,mem_insert,mem_singleton]
      change (if x = y ∨ x = z then a else 0) ≤ _
      split_ifs <;> first | linarith | tauto
    · rw [change_zero]
      exact add_nonneg (by split <;> first | assumption | exact le_rfl)
        (by split <;> first | assumption | exact le_rfl)
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by norm_num,change_scale]
  simp only [change_sum]
  have hsum := sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun z _ => h y z
  simp only [sum_add_distrib] at hsum
  rw [sum_comm (f := fun y z => expense (d := d) x a z y)] at hsum
  change _ ≤ (2*d.toNat:ℝ)*a
  linarith only [hsum,expense_sum x ha]

end Remove

end ExactHubbard
