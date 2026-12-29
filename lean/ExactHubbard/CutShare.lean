-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CrossTerms
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {L : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

lemma share_error {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (f : Finset ι → ℝ) (h : f ∅ = 0) :
    |(∑ S ∈ A.powerset, f S) - ∑ x ∈ A, share f x| ≤ crossingCost A f := by
  have he : A.powerset = Finset.univ.filter (fun S => S ⊆ A) := by ext; simp
  unfold share crossingCost
  rw [he,Finset.sum_filter,Finset.sum_comm (s := A),← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  by_cases hs : S ⊆ A
  · have hv : (∑ x ∈ A, if x ∈ S then f S / S.card else 0) = f S := by
      refine Eq.trans ?_ (split_share S f h)
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx =>
        ite_eq_right (fun hm => hx (hs hm))
    simp [hs,hv,crossing]
  by_cases hd : Disjoint S A
  · have hv : (∑ x ∈ A, if x ∈ S then f S / S.card else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_eq_right (fun hm => Finset.disjoint_left.mp hd hm hx)
    simp [hs,hv,hd,crossing]
  rw [ite_eq_right hs,zero_sub,abs_neg,ite_eq_left (show crossing A S from ⟨hd,hs⟩)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_ite,abs_zero,abs_div,Nat.abs_cast]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => by split <;> positivity)).trans_eq ?_
  exact split_share S (fun T => |f T|) (by simp [h])

def shareAt (f : Ensemble d L) (Z : Interaction d) (U a₀ μ : ℝ)
    (κ : V d L → ℝ) (x : V d L) :=
  atom f U a₀ μ κ x + (∑ y, link f U x y) + share (internal f Z U) x

lemma share_sum (hA : Z.BoundsAt U C₀ ε L) (f : Ensemble d L)
    (a₀ μ : ℝ) (κ : V d L → ℝ) :
    ∑ x, shareAt f Z U a₀ μ κ x = f.energy Z U a₀ μ Finset.univ κ := by
  simp only [shareAt,Finset.sum_add_distrib,share_all _ (on_empty_set hA f),regional,
    show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp]

/-- Retain the sign of the bonds omitted from a region. The input K
bounds the sign needed for this application, only on crossing bonds. -/
lemma bond_remainder (hl : 3 ≤ L) (A : SetOfSites d L) (F : V d L → V d L → ℝ)
    {K : ℝ} (hk : 0 ≤ K)
    (hoff : ∀ x y, ¬ (torusGraph d.toNat L).Adj x y → F x y = 0)
    (h : ∀ x ∈ A, ∀ y ∉ A, (torusGraph d.toNat L).Adj x y → F x y ≤ K) :
    (∑ x ∈ A, ∑ y, F x y) - (∑ x ∈ A, ∑ y ∈ A, F x y) ≤
      2*(d.toNat:ℝ)*K * (border (d := d) A).card := by
  let B := border (d := d) A
  have he (x : V d L) : ∑ y, F x y - ∑ y ∈ A, F x y = ∑ y ∈ Aᶜ, F x y := by
    rw [← Finset.sum_add_sum_compl A (F x)]; ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [he]
  have hp (x : V d L) (hx : x ∈ A) :
      (∑ y ∈ Aᶜ, F x y) ≤ if x ∈ B then 2*(d.toNat:ℝ)*K else 0 := by
    by_cases hb : x ∈ B
    · rw [ite_eq_left hb]
      calc
        _ ≤ ∑ y ∈ Aᶜ, if (torusGraph d.toNat L).Adj x y then K else 0 := by
          refine Finset.sum_le_sum fun y hy => ?_
          split
          · exact h x hx y (Finset.mem_compl.mp hy) ‹_›
          · rw [hoff x y ‹_›]
        _ ≤ ∑ y, if (torusGraph d.toNat L).Adj x y then K else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => by split <;> [exact hk; exact le_rfl]
        _ = _ := by
          rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,torus_degree _ _ hl]
          push_cast; rfl
    rw [ite_eq_right hb]
    exact (Finset.sum_eq_zero fun y hy => hoff x y
      (fun ha => hb (inside_border hx (Finset.mem_compl.mp hy) ha))).le
  apply (Finset.sum_le_sum hp).trans
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  have ht : A.filter (· ∈ B) ⊆ B := fun _ hx => (Finset.mem_filter.mp hx).2
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ht))
    (show 0 ≤ 2*(d.toNat:ℝ)*K by positivity)

end ExactHubbard.Join
