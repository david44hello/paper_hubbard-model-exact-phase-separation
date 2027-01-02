-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FaceSupport
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

namespace Faces
variable {L q Q : ℕ} [NeZero L]

def profile (q Q : ℕ) (z x : V d L) := blockCutoff d L q Q z x ^ 2

lemma bounds (hdiv : q ∣ Q) (hd : Q ∣ L) (z x : V d L) :
    profile (d := d) q Q z x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (blockCutoff_mem_Icc (d := d) hdiv hd z x).1
    (blockCutoff_mem_Icc (d := d) hdiv hd z x).2⟩

lemma regular (hdiv : q ∣ Q) (hd : Q ∣ L) (z x y : V d L)
    (ha : (torusGraph d.toNat L).Adj x y) :
    |profile (d := d) q Q z x - profile (d := d) q Q z y| ≤ 16 / (q:ℝ) := by
  have hx := blockCutoff_mem_Icc (d := d) hdiv hd z x
  have hy := blockCutoff_mem_Icc (d := d) hdiv hd z y
  unfold profile
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg hx.1 hy.1)]
  have hl := blockCutoff_regular (d := d) hdiv hd z x y ha
  have hh := mul_le_mul (show blockCutoff d L q Q z x + blockCutoff d L q Q z y ≤ 2
    by linarith only [hx.2,hy.2]) hl (abs_nonneg _) (by norm_num)
  exact hh.trans_eq (by ring)

lemma changes (hq : 0 < q) (hs : 2*q ≤ Q) (hL : 4*Q ≤ L) (z : V d L) :
    ((variationSet (d := d) (profile (d := d) q Q z)).card:ℝ) ≤
      16 * q * (Q:ℝ)^(d.toNat-1) := by
  refine le_trans (Nat.cast_le.mpr ?_) (size d hq hs hL)
  refine Finset.card_le_card_of_injOn (fun x => x-z) ?_ (fun _ _ _ _ h => sub_left_injective h)
  intro x hx
  obtain ⟨y,hy,hne⟩ := (Finset.mem_filter.mp hx).2
  by_contra hh
  exact hne (congrArg (fun t : ℝ => t^2)
    ((off_layer hq hs hL hh (Or.inr hy)).trans
      (off_layer hq hs hL hh (Or.inl (rfl : x = x))).symm))

lemma difference (hq : 0 < q) (hs : 2*q ≤ Q) (hL : 4*Q ≤ L) (hdiv : q ∣ Q)
    (hd : Q ∣ L) (x : V d L) :
    (∑ z : V d L, |(if x ∈ cube Q z then (1:ℝ) else 0) - profile (d := d) q Q z x|) ≤
      16 * q * (Q:ℝ)^(d.toNat-1) := by
  let f (y : V d L) := if y ∈ layer d L q Q then (1:ℝ) else 0
  have hf : (∑ z, f (x-z)) = ((layer d L q Q).card:ℝ) := by
    refine (Equiv.sum_comp (Equiv.subLeft x) f).trans ?_
    unfold f
    rw [Finset.sum_boole]; simp
  refine le_trans ?_ (size d hq hs hL)
  rw [← hf]
  refine Finset.sum_le_sum fun z _ => ?_
  unfold f
  by_cases hx : x-z ∈ layer d L q Q
  · rw [ite_eq_left hx,abs_le]
    have hb := bounds (d := d) hdiv hd z x
    split <;> constructor <;> linarith only [hb.1,hb.2]
  · rw [ite_eq_right hx,profile,off_layer hq hs hL hx (Or.inl rfl)]
    split <;> norm_num

end Faces

end ExactHubbard.Space
