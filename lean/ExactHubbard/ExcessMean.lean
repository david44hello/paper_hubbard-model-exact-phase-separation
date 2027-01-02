-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftedExcess
public import ExactHubbard.ReferenceFraction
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
open MeasureTheory WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexOrder
variable {L p l q n : ℕ} [NeZero L] [NeZero p]
    {R η τ C₂ w δ : ℝ} {K : Cells .d2 L R w} {W : Window}
open Join Restore
variable {g : TJConf (V .d2 L) → ℝ} {u : V .d2 L → Occupation .d2 L → ℝ}
  (ht : IsEvenTorusSize L) (hg : IsLocalGauge (torusGraph 2 L) g)
  (hu : ∀ t, FixedU.Spin.shiftSigns (d := .d2) t (u t)) (ψ : Recorded .d2 L n)

open FixedU.Marginal

include ht hg in
theorem supplied_excess {B : ℝ} (hB : 0 ≤ B)
    (W : Window) (h : Tests L p l q W R δ) (hd : 0 ≤ δ)
    (hr : 1 ≤ R) (hq : 4 ≤ q) (hs : 4*R ≤ (q:ℝ)) (hdiv : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hload : Reference.load R Finset.univ g (numbered ψ) ≤ B*vol .d2 R (Finset.univ : Region .d2 L))
    (Q : V .d2 L) (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun t =>
      familyExcess p l q W R (shifted hu ψ g t) Q/((q:ℝ)/R)^2) ≤
      Planar.refExcess p l q W R (ψ.waves g) + 75*δ*B := by
  let π := Outside.unifSiteLaw .d2 L
  let X t := familyExcess p l q W R (shifted hu ψ g t)
  let s := (q:ℝ)/R
  have hr0 := zero_lt_one.trans_le hr
  have hq0 : 0 < q := by omega
  have hs0 : 0 < s := by unfold s; positivity
  have mov (t) : Moves t (projectedFamily (numbered ψ) g) (shifted hu ψ g t) :=
    moves_of_numbered ht hg (hu t) _ (numbered_sectors ψ g)
  have he : π.mean (fun t => X t Q / s^2) = π.mean (fun t => X t 0 / s^2) := by
    unfold Law.mean
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight Q) (fun t => π.weight t * (X t 0 / s^2)))
    refine Finset.sum_congr rfl fun t _ => ?_
    have ha : X (t+Q) 0 = X t Q :=
      ((mov t).difference (mov (t+Q))).excess_eq hp hl hdiv W R hQ
    change π.weight t * (X t Q / s^2) = π.weight t * (X (t+Q) 0 / s^2)
    rw [ha]
  let Y := Absorb.fiveCube .d2 L q (0 : V .d2 L)
  let Z t := Reference.load R Y g ((numbered ψ).shift hu t)
  have hv : vol .d2 R Y ≤ (5:ℝ)^2 * s^2 := by
    simpa only [Y,s,Absorb.fiveCube,Dim.toNat,
      show (2*2+1:ℕ) = 5 from rfl,Nat.cast_ofNat] using
      GlueAverage.vol_nearCube (d := .d2) hr0 (Nat.le_of_dvd (NeZero.pos L) hdiv) 2 (0 : V .d2 L)
  have hZ : π.mean Z ≤ B*((5:ℝ)^2*s^2) :=
    (Reference.average_load (d := .d2) hg hu Y (numbered ψ) hload).trans
      (mul_le_mul_of_nonneg_left hv hB)
  let A t := Planar.excess p l q W R (translate t ψ g) 0
  have hb : π.mean (fun t => X t 0 / s^2) ≤
      π.mean (fun t => A t / s^2 + (3*δ/s^2)*Z t) := by
    apply π.mean_le
    intro t _
    have hi := discrepancy_zero ht hg hu ψ W h hd hr hq hs hdiv t
    change X t 0 ≤ A t + 3*δ*Z t at hi
    exact (div_le_div_of_nonneg_right hi (sq_nonneg s)).trans_eq (by ring)
  rw [Law.mean_add,Law.mean_scale] at hb
  refine he.trans_le (hb.trans (add_le_add le_rfl ?_))
  refine (mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 3*δ/s^2)).trans_eq ?_
  field_simp
  ring

end PlanarCost

end ExactHubbard.Coherent
