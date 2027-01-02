-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Charges
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c D : ℝ}

lemma debit_at (U b c D : ℝ) (s : G.Record) (X : Occupation d L) (i : Fin (G.k+1))
    (a : V d L) :
    G.debit U b c D i a (s i a) X =
      G.densityCost U b c D s i a * G.scale U i ^ d.toNat +
      ∑ x ∈ FixedU.doublons (d := d) X,
        if x ∈ G.support i a then G.densityCost U b c D s i a else 0 := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,nsmul_eq_mul]
  simp only [debit,perBlock,weightVolume,densityCost,tag,dite_eq_left (Nat.le_of_lt_succ i.isLt)]
  ring

lemma sum_debit (U b c D : ℝ) (s : G.Record) (X : Occupation d L) :
    G.accumulated (G.debit U b c D) s X =
      G.volumeCost U b c D s + ∑ x ∈ FixedU.doublons (d := d) X, G.siteCost U b c D s x := by
  simp only [accumulated,G.debit_at,Finset.sum_add_distrib,volumeCost,siteCost]
  congr 1
  rw [Finset.sum_comm (s := FixedU.doublons (d := d) X)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma tilt_identity (hu : 0 < U) (b c D : ℝ) (s : G.Record) (φ : Vec d L) :
    polaronR d U ^ 2 * ∑ x, G.tilt U b c D s x * expect (doubleOp x) φ =
      ∑ X, ‖φ X‖^2 * ∑ x ∈ FixedU.doublons (d := d) X, G.siteCost U b c D s x := by
  have hp := pow_pos (HubbardSurface.polaronR_pos d hu) 2
  simp only [doubleOp_expect_eq (d := d),Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  symm
  refine (Finset.sum_congr rfl fun x hx => ?_).trans
    (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_)
  · rw [ite_eq_left hx,tilt,← mul_assoc,mul_div_cancel₀ _ hp.ne',mul_comm]
  · simp [hx]

lemma reserve_eq (hu : 0 < U) (Z : Interaction d) (a₀ μ b c D : ℝ) (ψ : Vec d L)
    (s : G.Record) :
    G.reserve Z U a₀ μ b c (G.debit U b c D) ψ s =
      let φ := G.localized U b c s ψ
      grand Z U a₀ μ Finset.univ (G.tilt U b c D s) φ - G.volumeCost U b c D s * ‖φ‖^2 := by
  simp only [reserve,G.sum_debit,mul_add,Finset.sum_add_distrib]
  let φ := G.localized U b c s ψ
  rw [← Finset.sum_mul,← PiLp.norm_sq_eq_of_L2,← G.tilt_identity hu b c D s φ]
  simp only [grand,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero]
  ring

end ExactHubbard.Layout
