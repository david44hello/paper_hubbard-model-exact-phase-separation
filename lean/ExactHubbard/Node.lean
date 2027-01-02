-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Variation
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]
variable (ψ : Vec d L) (β : Occupation d L → ℝ)

def hopPenalty (x y : V d L) (X : Occupation d L) :=
  if (torusGraph d.toNat L).Adj x y ∧ occupancy (d := d) X x ≠ 1 ∧
      occupancy (d := d) X y = 1 then
    (β X - β (exchanged (d := d) X x y))^2 else 0

def hoppingBudget (β : Occupation d L → ℝ) (X : Occupation d L) : ℝ :=
  (1/2:ℝ) * ∑ x : V d L, ∑ y : V d L, hopPenalty (d := d) β x y X

def interactionBudget (Z : Interaction d) (β : Occupation d L → ℝ) (X : Occupation d L) : ℝ :=
  2 * ∑ S, onorm (d := d) (Z.term L S) * Osc (d := d) β X S ^ 2

lemma penalty_pair (x y : V d L) (h : (torusGraph d.toNat L).Adj x y) (X : Occupation d L) :
    moveCost (d := d) x y β X =
      hopPenalty (d := d) β x y X + hopPenalty (d := d) β y x X := by
  rw [moveCost,phase_norm,add_mul]
  simp only [hopPenalty,h,h.symm,true_and,moves,exchange_symm X x y,ite_mul,one_mul,zero_mul]

def bondAt (U : ℝ) (x y : V d L) : Op d L :=
  if (torusGraph d.toNat L).Adj x y then bondEnergy (d := d) U x y else 0

lemma each_edge (hn : numberOnly (d := d) β) (U : ℝ) (x y : V d L) :
    variation (d := d) ψ β (bondAt (d := d) U x y) ≤
      (∑ X, ‖ψ X‖^2 * (hopPenalty (d := d) β x y X + hopPenalty (d := d) β y x X))/2 := by
  unfold bondAt
  split
  · rename_i h
    simpa only [penalty_pair β x y h] using bond_variation ψ β hn U x y h.ne
  · rename_i h
    have h' : ¬ (torusGraph d.toNat L).Adj y x := fun he => h he.symm
    simp [hopPenalty,h,h']

lemma sum_orientations {ι : Type} [Fintype ι] (f : ι → ι → ℝ) :
    (∑ x, ∑ y, (f x y + f y x)) = 2 * ∑ x, ∑ y, f x y := by
  simp only [Finset.sum_add_distrib]
  rw [two_mul, Finset.sum_comm (f := fun x y => f y x)]

theorem all_edges (hn : numberOnly (d := d) β) (U : ℝ) :
    variation (d := d) ψ β (((1:ℂ)/2) •
      (∑ x : V d L, ∑ y : V d L, bondAt (d := d) U x y)) ≤
      ∑ X, ‖ψ X‖^2 * hoppingBudget (d := d) β X := by
  rw [show (1:ℂ)/2 = ((1/2:ℝ):ℂ) by norm_num, var_scale]
  simp only [var_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) fun y _ => each_edge ψ β hn U x y
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1/2)).trans
  simp only [← Finset.sum_div]
  have move (x : V d L) :
      (∑ y : V d L, ∑ X, ‖ψ X‖^2 * (hopPenalty (d := d) β x y X + hopPenalty (d := d) β y x X)) =
       ∑ X, ∑ y : V d L, ‖ψ X‖^2 * (hopPenalty (d := d) β x y X + hopPenalty (d := d) β y x X) :=
    Finset.sum_comm
  simp_rw [move]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  unfold hoppingBudget
  simp_rw [sum_orientations (fun x y => hopPenalty (d := d) β x y _)]
  simp only [Finset.mul_sum,Finset.sum_div]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)

theorem all_interactions (Z : Interaction d) (hg : GoodTerms (Z.term L)) :
    variation (d := d) ψ β (∑ S, Z.term L S) ≤
      ∑ X, ‖ψ X‖^2 * interactionBudget Z β X := by
  rw [var_sum]
  have h (S : SetOfSites d L) : variation (d := d) ψ β (Z.term L S) ≤
      ∑ X, ‖ψ X‖^2 * (2 * (onorm (d := d) (Z.term L S) * Osc (d := d) β X S ^ 2)) := by
    have hs := local_split S (Z.term L S) (hg.1 S).2.1 (hg.1 S).2.2 ψ β
    unfold variation
    apply (sub_le_iff_le_add'.mpr hs).trans
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)
  unfold interactionBudget
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Occupation d L)))]
  exact Finset.sum_le_sum fun S _ => h S

theorem region_split (Z : Interaction d) (U : ℝ) (hg : GoodTerms (Z.term L))
    (hn : numberOnly (d := d) β) :
    variation (d := d) ψ β (regionOp Z U Finset.univ) ≤
      ∑ X, ‖ψ X‖^2 * (hoppingBudget (d := d) β X + interactionBudget Z β X) := by
  have he : (Finset.univ : SetOfSites d L).powerset = Finset.univ := by ext; simp
  rw [regionOp,var_add,var_add,var_scale, doubles_split ψ β hn, mul_zero, add_zero,he]
  simp only [mul_add,Finset.sum_add_distrib]
  exact add_le_add (all_edges ψ β hn U) (all_interactions ψ β Z hg)

theorem node_split (Z : Interaction d) (U a₀ μ : ℝ) (hg : GoodTerms (Z.term L))
    (hn : numberOnly (d := d) β) :
    grand Z U a₀ μ Finset.univ 0 (weighted (d := d) (Real.cos ∘ β) ψ) +
    grand Z U a₀ μ Finset.univ 0 (weighted (d := d) (Real.sin ∘ β) ψ) ≤
      grand Z U a₀ μ Finset.univ 0 ψ + ∑ X, ‖ψ X‖^2 * price Z U β X := by
  have h := mul_le_mul_of_nonneg_left (region_split ψ β Z U hg hn)
    (sq_nonneg (polaronR d U))
  have hd := charge_split ψ β hn Finset.univ
  have hp : (∑ X, ‖ψ X‖^2 * price Z U β X) = polaronR d U ^ 2 *
      ∑ X, ‖ψ X‖^2 * (hoppingBudget (d := d) β X + interactionBudget Z β X) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hp]
  unfold variation at h hd
  simp only [grand, Pi.zero_apply, zero_mul, Finset.sum_const_zero,sub_zero]
  linarith only [h,congrArg (fun z : ℝ => μ * z) hd,
    congrArg (fun z : ℝ => a₀ * regionVol (d := d) U (Finset.univ : SetOfSites d L) * z)
      (split_mass ψ β)]

end ExactHubbard
