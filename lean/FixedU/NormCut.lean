-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BeforeCut
public import FixedU.Incidence
public import FixedU.SecondOrder
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L r : ℕ} [NeZero L] {κ C : ℝ} {A : Family d L}

def keep (r : ℕ) (A : Family d L) : Family d L :=
  fun S => if S.card ≤ r then A S else 0

def tail (r : ℕ) (A : Family d L) : Family d L :=
  fun S => if S.card ≤ r then 0 else A S

lemma keep_add_tail (r : ℕ) (A : Family d L) :
    total (keep r A) + total (tail r A) = total A := by
  rw [total,total,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ => by unfold keep tail; split <;> simp

lemma weight_at (h : weight κ A ≤ C) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then Real.exp (κ * S.card) *
      onorm (d := d) (A S) else 0) ≤ C :=
  (Finset.le_sup' _ (Finset.mem_univ x)).trans h

lemma Local.zero (h : Local A) : A ∅ = 0 := by
  by_contra hne
  obtain ⟨x⟩ := ((h ∅).1 hne).nonempty
  exact Finset.notMem_empty _ x.property

lemma total_onorm (h0 : A ∅ = 0) (h : weight κ A ≤ C) (hk : 0 ≤ κ) :
    onorm (d := d) (total A) ≤ torusSites d L * C := by
  let f (S : SetOfSites d L) := Real.exp (κ * S.card) * onorm (d := d) (A S)
  have hf (S) : 0 ≤ f S := mul_nonneg (Real.exp_pos _).le (onorm_nonneg _)
  have hb := touch_sum Finset.univ f C hf (fun x _ => weight_at h x)
  rw [Finset.card_univ, show Fintype.card (V d L) = torusSites d L by simp [V,Site,torusSites],
    mul_comm] at hb
  unfold onorm total
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun S _ => ?_).trans hb)
  split
  · rename_i hd
    have he : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      Finset.disjoint_left.mp hd hx (Finset.mem_univ x)
    simp [he,h0]
  · exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))

lemma weight_tail (r : ℕ) (h : weight κ A ≤ C) (hk : 0 ≤ κ) :
    weight 0 (tail r A) ≤ C * Real.exp (-(κ * (r:ℝ))) := by
  refine Finset.sup'_le _ _ (fun x _ => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_at h x) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hr : S.card ≤ r
  · simp only [tail,ite_eq_left hr,onorm,map_zero,norm_zero,mul_zero,ite_self]
    split <;> positivity
  by_cases hx : x ∈ S
  · simp only [tail,ite_eq_right hr,ite_eq_left hx,zero_mul,Real.exp_zero,one_mul]
    rw [mul_right_comm,← Real.exp_add]
    exact le_mul_of_one_le_left (onorm_nonneg _) (Real.one_le_exp (by
      have hl : (r:ℝ) ≤ S.card := Nat.cast_le.mpr (le_of_not_ge hr)
      linarith [mul_le_mul_of_nonneg_left hl hk]))
  · simp [hx]

lemma tail_onorm (r : ℕ) (h : weight κ A ≤ C) (hk : 0 ≤ κ) :
    onorm (d := d) (total (tail r A)) ≤ torusSites d L * (C * Real.exp (-(κ * (r:ℝ)))) :=
  total_onorm (by simp [tail]) (weight_tail r h hk) le_rfl

lemma fourth_moment (h : weight κ A ≤ C) (hk : 0 < κ) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then (S.card : ℝ)^4 * onorm (d := d) (A S)
      else 0) ≤ 24 / κ^4 * C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_at h x) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weight_four _ _ hk (Nat.cast_nonneg _)) (onorm_nonneg _)
  · simp

end BeforeCut

end FixedU
