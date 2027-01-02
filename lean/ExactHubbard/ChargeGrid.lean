-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Model
public import WeakExchange.PlanIsoperim
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Earlier projected payment with an empty test occupancy gives exactly
the unweighted part for the new three kinds of cubes. -/
theorem signed_grid_bound (D : Grid d L q) {m : ℕ} (hm : m*q ≤ L)
    {o : Sites d L} (ho : o ∈ corners d L q)
    (u : Sites d L → Kind) (hu : ∀ x, u x = .full ∨ u x = .void ∨ u x = .low)
    (a : Sites d L → ℝ) :
    let A := gridBox d L q m o
    let P := (∑ x ∈ A, if u x = .low then 1 + |a x| else 0) +
      (∑ x ∈ A, ∑ y ∈ A,
        if u x = .full ∧ u y = .void ∧ torusMaxDist x y ≤ q then (1:ℝ) else 0)
    ((A.filter fun x => u x = .full).card : ℝ) *
      ((A.filter fun x => u x ≠ .full).card : ℝ) ≤
      3 ^ d.toNat * (m:ℝ) ^ (d.toNat+1) * P := by
  have hr (x) : (u x).rich ↔ u x = .full := by
    rcases hu x with h|h|h <;> simp [h, Kind.rich]
  have hmixed (x) : (u x).mixed ↔ u x = .low := by
    rcases hu x with h|h|h <;> simp [h, Kind.mixed]
  have hs (x) : (u x).sparse ↔ u x = .void := by
    rcases hu x with h|h|h <;> simp [h, Kind.sparse]
  have hn (x) : u x ≠ .occupied := by
    rcases hu x with h|h|h <;> simp [h]
  have h := D.gridBox_isoperimetric (J := 1) zero_lt_one hm ho u ∅
  simp only [Grid.payOn,hr,hmixed,hs,hn,Finset.filter_false,Finset.card_empty,
    Nat.cast_zero,zero_div,add_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (by positivity))
  apply Finset.sum_le_sum
  intro x _
  split
  · simp [Grid.occ,blockCount]
  · exact le_rfl

end ExactHubbard
