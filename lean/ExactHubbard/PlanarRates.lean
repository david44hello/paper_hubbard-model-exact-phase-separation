-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarMixed
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]

/-- Pay for the change of occupation, the trace loss, and positive
discrepancies on a single fixed mesh. -/
lemma planar_price_arithmetic {A B C D E F G H K N V b c e s d δ δ' δ'' r x y z : ℝ}
    (hV : 0 ≤ V) (hB : 0 ≤ B) (hc : 0 < c) (he : 0 < e) (he' : e ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ e) (hδ : 0 ≤ δ) (hδ1 : δ ≤ e)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hsize : K + 2*N ≤ B*V)
    (hx : x ≤ e) (hy : y ≤ e) (hz : z ≤ e) (hr : r ≤ e)
    (hξ : δ' ≤ e) (hε : δ'' ≤ e)
    (hF : 0 ≤ F) (hG : F*G ≤ e) (hl : H ≤ G*K)
    (hA : A ≤ δ''*V) (hb : 0 ≤ b)
    (hbad : c*b ≤ E + δ'*V + F*H)
    (henergy : E + (1+d)*D ≤ A + x*K + y*N + z*V)
    (hminus : -δ * (K + 2*N) ≤ D)
    (hplus : 1/441 * C - δ*K - 2*δ*N - r*N ≤ D)
    (hcs : 5000*(1+B)*e ≤ c*s) (hs : 5000*(1+B)*e ≤ s) :
    b ≤ s*V ∧ C ≤ s*V := by
  have hve := mul_nonneg he.le hV
  have hbe := mul_nonneg he.le (mul_nonneg hB hV)
  have hkn := mul_le_mul_of_nonneg_left hsize he.le
  have hf := mul_le_mul_of_nonneg_left hl hF
  rw [← mul_assoc] at hf
  have h : c*b + (1+d)*D ≤ (3+2*B)*e*V := by
    linarith only [henergy,hbad,hA,mul_le_mul_of_nonneg_right hξ hV,
      mul_le_mul_of_nonneg_right hε hV,mul_le_mul_of_nonneg_right hz hV,
      mul_le_mul_of_nonneg_right hx hK,mul_le_mul_of_nonneg_right hy hN,
      hf.trans (mul_le_mul_of_nonneg_right hG hK),hkn,mul_nonneg he.le hN]
  have hbase := (mul_le_mul_of_nonneg_left hsize hδ).trans
    (mul_le_mul_of_nonneg_right hδ1 (mul_nonneg hB hV))
  have hm : -(e*(B*V)) ≤ D := by linarith only [hbase,hminus]
  have hmax : D ≤ (3+2*B)*e*V := by
    by_cases hD : 0 ≤ D
    · linarith only [h,mul_nonneg hc.le hb,mul_nonneg hd.le hD]
    exact (le_of_not_ge hD).trans (by positivity)
  constructor
  · apply le_of_mul_le_mul_left _ hc
    have hmin := mul_le_mul_of_nonneg_left hm hd.le
    have h₁ := mul_le_of_le_one_left hbe (hd1.trans he')
    linarith only [h,hmin,hm,h₁,hve,hbe,mul_le_mul_of_nonneg_right hcs hV]
  · linarith only [hplus,hmax,hbase,mul_le_mul_of_nonneg_right hr hN,
      hkn,hve,hbe,mul_nonneg he.le hK,mul_nonneg he.le hN,mul_le_mul_of_nonneg_right hs hV]

end PlanarCost

end ExactHubbard.Coherent
