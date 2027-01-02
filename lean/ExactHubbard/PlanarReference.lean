-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarTests
public import ExactHubbard.PlanarRates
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
variable {p l q n : ℕ} [NeZero p] {R μ m τ δ w η b cT cp c₀ C₂ ξ : ℝ}
    {D : WeakExchange.Grid .d2 L q} {W : Window} {K : Cells .d2 L R w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

variable {e d B v a : ℝ}

/-- Conditions on the two cell lengths are checked separately. -/
structure RefMesh (L p l q : ℕ) [NeZero L] [NeZero p] (W : Window)
    (R μ τ w η cT c₀ d δ e : ℝ) : Prop where
  cells : CellParams L p l
  fine : 2*l ≤ q
  size : 100*l+6 < L
  rate : kinRate W l R μ d τ ≤ e
  loss : (cT*c₀ * lossCoeff w η) * lossRate l R τ ≤ e
  wall : volRate l q L τ ≤ e
  test : Tests L p l q W R δ

structure RefSetup (D : WeakExchange.Grid .d2 L q) (W : Window) (K : Cells .d2 L R w)
    (m μ τ η cT c₀ d δ e ξ B v : ℝ) : Prop where
  even : IsEvenTorusSize L
  big : 14*q ≤ L
  grid : K.k ∣ q
  offset : K.offset = 0
  radius : 1 ≤ R
  width : 8 ≤ w
  thresh : 0 < η
  trace : 0 < τ
  lower : 1 ≤ (q:ℝ)/R
  scale : 352 / ((q:ℝ)/R)^2 ≤ e
  alpha : 0 ≤ W.α
  alpha' : W.α ≤ 1
  stop : W.stop ≤ q
  exponent : 0 < cT
  cell : 0 < c₀
  base : 0 ≤ B
  slack : e ∈ Set.Ioc (0:ℝ) 1
  slope : |m-R^2*μ| ≤ e
  bulk : ξ ≤ e
  excess : d ∈ Set.Ioc (0:ℝ) e
  trunc : δ ∈ Set.Icc (0:ℝ) e
  bad : 5000*(1+B)*e ≤ cT*c₀*v
  gain : 5000*(1+B)*e ≤ v

set_option maxHeartbeats 1900000 in
theorem reference_charges
    (H : RefSetup D W K m μ τ η cT c₀ d δ e ξ B v)
    (M : RefMesh L p l q W R μ τ w η cT c₀ d δ e)
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ T)
    {f : Family (Fin n) L} (hf : nsq f = 1) :
    let J := (Finset.univ : Region .d2 L)
    let V := vol .d2 R J
    R^2 * kinetic .d2 J f + 2*occupation .d2 J f ≤ B*V →
    surfaceEnergy .d2 R m J f ≤ e*V →
    badVolume p l K τ η f ≤ v * V ∧
    (∑ z ∈ corners .d2 L q, familyExcess p l q W R f z) ≤ v * V := by
  intro J V hsize hsurf
  have hR := zero_lt_one.trans_le H.radius
  have hw : 0 < w := by linarith only [H.width]
  have hwR := one_le_mul_of_one_le_of_one_le (by linarith only [H.width] : 1 ≤ w) H.radius
  have hL : 4 ≤ L := by have := H.big; have := D.positive; omega
  have hbad := bad_bound hR hw hwR H.thresh H.exponent H.cell H.grid H.offset hcb p l τ hf
  have henergy := family_energy H.even hL D M.cells M.fine M.size W H.trace hR H.excess.1 hf m μ
  have hloss := family_loss D M.cells M.fine M.size H.trace hR f
  have hm := M.test.total_lower H.trunc.1 H.lower f
  have hp := M.test.total_positive H.trunc.1 (H.trunc.2.trans H.slack.2)
    H.lower D H.big H.alpha H.alpha' H.stop hR f
  have hn : 0 ≤ badVolume p l K τ η f := by
    unfold badVolume Planar.measured Planar.labelMean Law.mean
    refine Finset.sum_nonneg fun P _ => mul_nonneg (Law.nonnegative _ _)
      (integral_nonneg fun ω => mul_nonneg (Finset.sum_nonneg fun _ _ =>
        partSpinLabelWeight_nonneg _ _ _) ?_)
    simp only [Bool.false_eq_true,ite_false,Outside.untruncBadCharge]
    refine Finset.sum_nonneg fun _ _ => ?_
    split
    · exact add_nonneg zero_le_one (Pair.localTrace_nonneg ..)
    exact le_rfl
  have hF : 0 ≤ cT*c₀*lossCoeff w η := by
    have hx := Outside.one_le_cellBadConst .d2 hw.le (mul_pos zero_lt_two H.thresh)
    exact mul_nonneg (mul_pos H.exponent H.cell).le
      (mul_nonneg (by positivity) (zero_le_one.trans hx))
  exact planar_price_arithmetic (show 0 ≤ V by unfold V vol; positivity) H.base
    (mul_pos H.exponent H.cell) H.slack.1 H.slack.2 H.excess.1 H.excess.2 H.trunc.1 H.trunc.2
    (mul_nonneg (sq_nonneg _) (Crude.kinetic_nonneg _ _ _)) (Crude.occupation_nonneg _ _ _) hsize
    M.rate H.slope M.wall H.scale H.bulk le_rfl hF M.loss hloss hsurf hn hbad henergy hm hp H.bad H.gain

end PlanarCost

end ExactHubbard.Coherent
