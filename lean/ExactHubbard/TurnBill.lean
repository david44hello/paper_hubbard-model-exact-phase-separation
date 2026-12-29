-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnBase
import all FixedU.GainBill
import all FixedU.GainPriceLimit
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

def Bill.costAt (B : Bill) (C δ w β κ l s : ℝ) :=
  (1+δ)*(
    (1+C*δ) * (B.free + turn * ((1+δ)*B.jump + (1+δ⁻¹)*κ^2/l^2 * B.change)) +
    C*δ * (w * B.weak + β * B.mark) +
    C/δ^2 * (1/(s*l) * B.noise)) +
  (1+1/δ) * (4/s^2) * B.error

lemma Bill.cost_bothAt (f : Fin 2 → Bill) (C δ w β κ l s : ℝ) :
    (both f).costAt C δ w β κ l s = ∑ a, (f a).costAt C δ w β κ l s := by
  simp only [costAt,both,Finset.sum_add_distrib,← Finset.mul_sum]

theorem Paid.costAt {f : Bills L} {B : Bill} (h : Paid f B) {C δ w β : ℝ}
    (hC : 0 ≤ C) (hd : 0 < δ) (hw : 0 ≤ w) (hb : 0 ≤ β) (κ l s : ℝ)
    (hl : 0 ≤ l) (hs : 0 ≤ s) :
    Covers (fun v Y ω => (f v Y ω).costAt C δ w β κ l s) (B.costAt C δ w β κ l s) := by
  have hj := (h.jump.scale (show 0 ≤ 1+δ by positivity)).add
    (h.change.scale (show 0 ≤ (1+δ⁻¹)*κ^2/l^2 by positivity))
  have he := (h.free.add (hj.scale turn_nn)).scale
    (show 0 ≤ 1+C*δ by positivity)
  have ht := ((h.weak.scale hw).add (h.mark.scale hb)).scale (show 0 ≤ C*δ by positivity)
  have hn := (h.noise.scale (show 0 ≤ 1/(s*l) by positivity)).scale (show 0 ≤ C/δ^2 by positivity)
  exact (((he.add ht).add hn).scale (show 0 ≤ 1+δ by positivity)).add
    (h.error.scale (show 0 ≤ (1+1/δ)*(4/s^2) by positivity))

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardPlane (turn)

variable {A C d l s κ e j I T : ℝ}

lemma limit_jumpAt (hd : 0 < d) (hd1 : d ≤ 1) (hl : 0 < l)
    (hk : 0 ≤ κ) (hk1 : κ ≤ d^2) (he : 0 ≤ e) (hj : 0 ≤ j) :
    e + turn * ((1+d)*j + (1+d⁻¹)*κ^2/l^2 * (8*l^2*e)) ≤
      (1+17*d) * (e + turn*j) := by
  have hk' : κ ≤ d := hk1.trans (by nlinarith)
  have h1 : (1+d⁻¹)*κ^2/l^2 * (8*l^2*e) ≤ 16*d*e := by
    calc _ ≤ (1+d⁻¹)*d^2/l^2 * (8*l^2*e) := by gcongr
      _ = 8*(1+d)*d*e := by field_simp; ring
      _ ≤ 16*d*e := by nlinarith only [mul_le_mul_of_nonneg_right hd1 (show 0 ≤ d*e by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h1 turn_nn,
    mul_le_mul_of_nonneg_right turn_one (mul_nonneg hd.le he),
    mul_nonneg hd.le he,mul_nonneg turn_nn (mul_nonneg hd.le hj)]

theorem cost_limitAt (hd : 0 < d) (hd1 : d ≤ 1) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hl : 0 < l) (hs : 0 < s) (hls : l ≤ d*s) (hk : 0 ≤ κ) (hk1 : κ ≤ d^2)
    (ht : 0 ≤ T) (he : 0 ≤ e) (hj : 0 ≤ j) (hI : I ≤ T) (hh : e + turn*j ≤ I + A*d*T) :
    (limitBill A d l s T e j).costAt C d (weakWeight d l) (markWeight d s) κ l s ≤
      I + priceConstant A C*d*T := by
  have hp : 0 ≤ e + turn*j := by have := turn_nn; positivity
  refine le_trans ?_ (price_expand hd hd1 hc ha ht hp hI hh)
  unfold Bill.costAt limitBill
  dsimp only
  refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (limit_jumpAt hd hd1 hl hk hk1 he hj) (by positivity))
    (le_of_eq ?_)) (le_of_eq ?_)) (by positivity)) (limit_remainder hd hd1 hs hls ht)
  · unfold weakWeight markWeight
    field_simp
  · field_simp

end SquareTJ.Large31
