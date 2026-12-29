-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.GroundWindow
public import FixedU.ChainZ
public import WeakExchange.ExpectedCount
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L q k r M N : ℕ} [NeZero L] {J b ε u w c m a η : ℝ}

/-- The all-origin count in the actual occupation representation. -/
def originMean (J b ε : ℝ) (N : ℕ) (ψ : Vec d L) : ℝ :=
  ∑ X, ‖ψ X‖ ^ 2 * ((middleSites d J b ε N (vacant (d := d) X)).card:ℝ)

theorem window_origin_le (ψ : Vec d L)
    (hl : ε * (rhoStarConst d * width d J N ^ d.toNat) ≤ u-w)
    (hu : u+w ≤ (1-8*b) * (rhoStarConst d * width d J N ^ d.toNat)) :
    windowWeight (d := d) N u w ψ ≤ originMean (d := d) J b ε N ψ := by
  classical
  unfold windowWeight eventMass originMean
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun X _ => ?_
  unfold middleSites
  rw [← Finset.sum_boole,Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have he : (vacant (d := d) X ∩ cube N z).card =
      ((cube N z).filter fun x => (x,0) ∉ X ∧ (x,1) ∉ X).card := by
    rw [Finset.inter_comm]
    congr 1
    ext x
    simp [vacant]
  by_cases ht : |vacantCount (d := d) N z X - u| ≤ w
  · have hh : hardMiddle d J b ε N z (vacant (d := d) X) := by
      unfold hardMiddle
      rw [he]
      unfold vacantCount at ht
      dsimp only
      constructor <;> linarith only [hl,hu,(abs_le.mp ht).1,(abs_le.mp ht).2]
    simp only [ite_eq_left ht,ite_eq_left hh,mul_one,le_refl]
  · rw [ite_eq_right ht]
    split <;> positivity

lemma reading_origin_sum (R : Reading d L q) (J b ε : ℝ) (N : ℕ) (ψ : Vec d L) :
    ∑ i, originMean (d := d) J b ε N (R.leaf ψ i) = originMean (d := d) J b ε N ψ := by
  unfold originMean
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [Reading.leaf,maskHoles,WithLp.ofLp_toLp,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,← Finset.sum_mul,R.complete,one_mul]



end FixedU
