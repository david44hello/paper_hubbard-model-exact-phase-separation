-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarTrace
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

open WeakExchange.ReadingMatch FixedU.Marginal

set_option maxHeartbeats 1900000 in
theorem empty_draw (hR : 0 < R) (hw : 8 ≤ w) (hη : 0 ≤ η)
    (K : Cells .d2 L R w) (τ : ℝ) (P : PartDraw .d2 L p l)
    {f : Family (Fin n) L} (hf : nsq f = 1) :
    let J := (Finset.univ : Region .d2 L)
    rhoStarConst .d2 * fullCellMean P f τ (fun r Z => untruncEmptyVolume K η Z r J) ≤
      (rhoStarConst .d2 + η) * vol .d2 R J +
        fullCellMean P f τ (fun r Z => untruncBadCharge K η Z r J) - traceAt P f J := by
  intro J
  let ν := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  let Z := fun ω => partNoReadRegion τ P J ω
  let A := (rhoStarConst .d2 + η) * vol .d2 R J
  have hm : Integrable (mass P f) ν :=
    integrable_finsetSum _ fun i _ => (integral_partSpinLabelWeight P (fun x => f x i)).1
  have hn : (∫ ω, mass P f ω ∂ν) = 1 := by
    unfold mass
    rw [integral_finsetSum _ fun i _ => (integral_partSpinLabelWeight P (fun x => f x i)).1]
    exact (Finset.sum_congr rfl fun i _ => (integral_partSpinLabelWeight P (fun x => f x i)).2).trans
      ((family_nsq f).trans hf)
  have htile : (K.inside J).biUnion K.box = J := by
    have he : K.inside J = K.origins := by ext z; simp [Cells.inside,J]
    rw [he]
    exact K.origins_biUnion_univ
  have hi := bad_integral P f J K τ η
  have ht := trace_integral P f J
  have hsum : Integrable (fun ω => mass P f ω * A +
      mass P f ω * untruncBadCharge K η (Z ω) (raw P f ω) J) ν := (hm.mul_const A).add hi
  unfold fullCellMean traceAt
  rw [← integral_const_mul]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) (hsum.sub ht)
    (Filter.Eventually.of_forall fun ω => ?_)).trans_eq ?_
  · refine mul_nonneg (Sec1.rhoStarConst_pos .d2).le (mul_nonneg (mass_nonneg ..)
      (Finset.sum_nonneg fun _ _ => ?_))
    split
    · unfold vol
      exact div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    exact le_rfl
  · have h := RefCells.local_account K hR hw hη htile (raw P f ω) rfl (Z ω)
    dsimp only [Pi.sub_apply]
    rw [untruncEmptyVolume_eq_rawEmptyVolume,untruncBadCharge_eq_rawBadCharge]
    rw [mul_left_comm,← mul_add,← mul_sub]
    exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr h) (mass_nonneg ..)
  · simp only [Pi.sub_apply]
    rw [integral_sub hsum ht,integral_add (hm.mul_const A) hi,integral_mul_const,hn,one_mul]

theorem empty_bound (hR : 0 < R) (hw : 8 ≤ w) (hη : 0 ≤ η)
    (K : Cells .d2 L R w) (τ : ℝ) (p l : ℕ) [NeZero p]
    {f : Family (Fin n) L} (hf : nsq f = 1) :
    let J := (Finset.univ : Region .d2 L)
    rhoStarConst .d2 * measureOn p l K τ η true f J ≤
      (rhoStarConst .d2 + 2*η) * vol .d2 R J + badVolume p l K τ η f - occupation .d2 J f := by
  intro J
  have h := (uniformLaw (PartDraw .d2 L p l)).mean_le fun P _ =>
    empty_draw hR hw (mul_nonneg zero_le_two hη) K τ P hf
  have ms (π : WeakExchange.Law (PartDraw .d2 L p l)) (X Y : PartDraw .d2 L p l → ℝ) :
      π.mean (fun P => X P - Y P) = π.mean X - π.mean Y := by
    simp only [Law.mean,mul_sub,Finset.sum_sub_distrib]
  rw [Law.mean_scale,ms,Law.mean_add,Law.mean_const,mean_trace] at h
  exact h

end PlanarCost

end ExactHubbard.Coherent
