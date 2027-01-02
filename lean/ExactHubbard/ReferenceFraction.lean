-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShiftedReference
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

include ht hg in
theorem mean_at_corner (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0)
    (τ η : ℝ) (j : Bool) {Q : V .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun t =>
      measureOn p l K τ η j (shifted hu ψ g t) (cube q Q)) =
      ((q:ℝ)/R)^2 * Planar.ref p l q K τ η (ψ.waves g) j := by
  let F (t a : V .d2 L) := measureOn p l K τ η j (shifted hu ψ g t) (cube q a)
  let π := Outside.unifSiteLaw .d2 L
  have mov (t) : Moves t (projectedFamily (numbered ψ) g) (shifted hu ψ g t) :=
    moves_of_numbered ht hg (hu t) _ (numbered_sectors ψ g)
  have he (t) : F (t+Q) 0 = F t Q := by
    have H := Moves.shift_corner hp hl hd K hk ho τ η ((mov t).difference (mov (t+Q))) hQ
    cases j
    · exact H.2
    · exact H.1
  have hs : 0 < ((q:ℝ)/R)^2 := by positivity
  rw [Planar.ref,Law.mean,Law.mean,Finset.mul_sum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight Q) (fun t =>
    ((q:ℝ)/R)^2 * (π.weight t * (Planar.measured p l K τ η (translate t ψ g) (cube q 0) j /
      ((q:ℝ)/R)^2))))
  refine Finset.sum_congr rfl fun t _ => ?_
  change π.weight t * F t Q = ((q:ℝ)/R)^2 * (π.weight (t+Q) *
    (Planar.measured p l K τ η (translate (t+Q) ψ g) (cube q 0) j / ((q:ℝ)/R)^2))
  rw [← shifted_measure ht hg hu ψ (t+Q) hp hl hd K hk ho,← he]
  change _ = ((q:ℝ)/R)^2 * (π.weight t * (F (t+Q) 0 / ((q:ℝ)/R)^2))
  field_simp

include ht hg in
theorem mean_enlarged (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0)
    (τ η : ℝ) (j : Bool) {Q : V .d2 L} (hQ : Q ∈ corners .d2 L q)
    (hn : 0 ≤ Planar.ref p l q K τ η (ψ.waves g) j) :
    (Outside.unifSiteLaw .d2 L).mean (fun t =>
      measureOn p l K τ η j (shifted hu ψ g t) (enlarged .d2 L q Q)) ≤
      9*((q:ℝ)/R)^2 * Planar.ref p l q K τ η (ψ.waves g) j := by
  let X := Outside.enlargedCorners .d2 L q 1 Q
  have hs : X ⊆ corners .d2 L q := Finset.filter_subset _ _
  have h3 (t) : measureOn p l K τ η j (shifted hu ψ g t) (enlarged .d2 L q Q) =
      ∑ z ∈ X, measureOn p l K τ η j (shifted hu ψ g t) (cube q z) := by
    have h := measured_tile K hk ho hd hs p l τ η j (shifted hu ψ g t)
    rw [show X.biUnion (cube q) = enlarged .d2 L q Q from Outside.enlargedRegion_one_eq Q] at h
    exact h.symm
  simp_rw [h3]
  rw [Law.mean_sum]
  rw [Finset.sum_congr rfl (fun z hz => mean_at_corner ht hg hu ψ hr hq hd hp hl K hk ho τ η j (hs hz))]
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  have hcard : (X.card:ℝ) ≤ 9 := by
    exact_mod_cast (show X.card ≤ 9 from Outside.enlargedCorners_card_le hq hd 1 hQ)
  gcongr

end PlanarCost

end ExactHubbard.Coherent
