-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FineZero
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c ε C₀ : ℝ} {a : V d L} {X : Occupation d L} {T : SetOfSites d L}
  {Z : Interaction d}

lemma fine_interactions (hu : 0 < U) (hb : 0 < b) (hs : 1 ≤ G.scale U 0)
    (hl : breakScale d b < G.scale U 0) (hR : 9 ≤ polaronR d U)
    (ha : a ∈ G.centers 0) (hcan : G.Canonical)
    (hx : G.readWeight U b c 0 .neither (G.u U X 0 a) ≠ 0)
    (hA : Z.BoundsAt U C₀ ε L) (he : ε ≤ 1) (low : Bool) :
    polaronR d U ^ 2 * oscSum Z (G.fineMask U a low) X ≤
      16 * (exchangeJ U * (G.support 0 a).card) := by
  let w := fun T : SetOfSites d L =>
    ((T.card:ℝ)^4 + Real.exp (rate d U * T.card)) * onorm (d := d) (restrict Z.tail L T)
  have hw (T) : 0 ≤ w T := mul_nonneg (by positivity) (onorm_nonneg _)
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have ht := touch_sum (G.support 0 a) w (exchangeJ U) hw
    (fun x _ => (hA.2.2.2 x).trans (mul_le_of_le_one_left hj.le he))
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 16))
  rw [oscSum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  by_cases hz : Z.term L T = 0
  · simp only [hz,onorm,map_zero,norm_zero,zero_mul,mul_zero]
    split
    · norm_num
    · exact mul_nonneg (by norm_num) (hw _)
  have hg := ((combined_terms hA).1 T).1 hz
  by_cases hd : Disjoint T (G.support 0 a)
  · rw [G.fine_zero hu hb hs hl ha hcan hx hg (.inr hd),ite_eq_left hd]; norm_num
  rw [ite_eq_right hd]
  by_cases hT : (T.card:ℝ) ≤ Real.sqrt (polaronR d U)
  · rw [G.fine_zero hu hb hs hl ha hcan hx hg (.inl hT)]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact mul_nonneg (by norm_num) (hw _)
  have hn : Real.sqrt (polaronR d U) < T.card := lt_of_not_ge hT
  have hbig : 3 < T.card := by
    have h' : (3:ℝ) ≤ Real.sqrt (polaronR d U) :=
      Real.le_sqrt_of_sq_le (by norm_num; exact hR)
    exact_mod_cast h'.trans_lt hn
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn.le 4
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (HubbardSurface.polaronR_pos d hu).le] at hpow
  have hv : polaronR d U ^ 2 ≤ (T.card:ℝ)^4 + Real.exp (rate d U * T.card) :=
    hpow.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  have eq : Z.term L T = restrict Z.tail L T := by
    rw [Interaction.term,Pi.add_apply,(hA.2.2.1 T).1 hbig,zero_add]
  rw [eq,← mul_assoc,mul_comm (_ * _) (_^2)]
  exact mul_le_mul (G.fine_uniform U a low X T)
    (mul_le_mul_of_nonneg_right hv (onorm_nonneg _))
    (mul_nonneg (sq_nonneg _) (onorm_nonneg _)) (by norm_num)

lemma fine_cost (hu : 0 < U) (hb : 0 < b) (hs : 1 ≤ G.scale U 0)
    (hl : breakScale d b < G.scale U 0) (hR : 9 ≤ polaronR d U)
    (ha : a ∈ G.centers 0) (hcan : G.Canonical)
    (hx : G.readWeight U b c 0 .neither (G.u U X 0 a) ≠ 0)
    (hA : Z.BoundsAt U C₀ ε L) (he : ε ≤ 1) (low : Bool) :
    price Z U (G.fineMask U a low) X ≤
      32 * 4 ^ d.toNat * G.scale U 0 ^ d.toNat / polaronR d U ^ 2 := by
  have hR' : 1 ≤ polaronR d U := by linarith
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  change polaronR d U^2 * (1/2 * moveSum (d := d) X (G.fineMask U a low) +
    2 * oscSum Z (G.fineMask U a low) X) ≤ _
  rw [G.fine_move_zero hu hb hs hl hR' ha hcan hx,mul_zero,zero_add,mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (G.fine_interactions hu hb hs hl hR ha hcan hx
    hA he low) (by norm_num : (0:ℝ) ≤ 2))
  have ht := G.support_volume (Nat.zero_le G.k) ha
  rw [← G.scale_identity hu,mul_pow] at ht
  have hh := Absorb.polaronR_sq_mul_exchange d hj
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hh
  have hp := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have heq := mul_inv_cancel₀ hp.ne'
  rw [← hh] at heq
  rw [le_div_iff₀ (pow_pos (HubbardSurface.polaronR_pos d hu) _)]
  have h₁ := mul_le_mul_of_nonneg_left ht (mul_pos
    (pow_pos (HubbardSurface.polaronR_pos d hu) 2) hj).le
  have h₂ := congrArg (fun z : ℝ => z * 4^d.toNat * G.scale U 0 ^ d.toNat) heq
  linarith only [h₁,h₂]

end ExactHubbard.Layout
