-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarCharge
public import ExactHubbard.PlanarEnergy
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

set_option maxHeartbeats 2400000 in
theorem bad_bound (hR : 0 < R) (hw : 0 < w) (hwR : 1 ≤ w*R)
    (hη : 0 < η) (hcT : 0 < cT) (hc₀ : 0 < c₀)
    (hk : K.k ∣ q) (hk0 : K.offset = 0)
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ T)
    (p l : ℕ) [NeZero p] (τ : ℝ) {f : Family (Fin n) L} (hf : nsq f = 1) :
    (cT*c₀) * badVolume p l K τ η f ≤
      totalEx p l W R μ τ f + ξ * vol .d2 R (Finset.univ : Region .d2 L) +
      (cT*c₀ * lossCoeff w η) * totalLoss p l τ f := by
  let A := ξ * vol .d2 R (Finset.univ : Region .d2 L)
  let B := cT*c₀ * lossCoeff w η
  let π := uniformLaw (PartDraw .d2 L p l)
  let ν := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  let v (i : Fin n) (x) := f x i
  let wt (P : PartDraw .d2 L p l) (i : Fin n) := partSpinLabelWeight P (v i)
  let Ω := fun (P : PartDraw .d2 L p l) ω => partNoReadRegion τ P Finset.univ ω
  let E (P : PartDraw .d2 L p l) (i : Fin n) := fun ω =>
    wt P i ω * (partTruncPair P (Ω P ω) (v i) ω).excess W R μ Finset.univ
  let V (P : PartDraw .d2 L p l) (i : Fin n) := fun ω =>
    wt P i ω * (partRawPair P (v i) ω).localTrace (Ω P ω)ᶜ
  have ha (P : PartDraw .d2 L p l) :
      cT*c₀ * fullCellMean P f τ (fun r Z => untruncBadCharge K (2*η) Z r Finset.univ) ≤
      (∑ i, ∫ ω, E P i ω ∂ν) + A + B * ∑ i, ∫ ω, V P i ω ∂ν := by
    have he (i) : Integrable (E P i) ν := (integral_costs p l W R μ τ (v i) P).1
    have hl (i) : Integrable (V P i) ν := (integral_costs p l W R μ τ (v i) P).2
    have hm : Integrable (mass P f) ν :=
      integrable_finsetSum _ fun i _ => (integral_partSpinLabelWeight P (v i)).1
    have hn : (∫ ω, mass P f ω ∂ν) = 1 := by
      unfold mass
      rw [integral_finsetSum _ fun i _ => (integral_partSpinLabelWeight P (v i)).1]
      exact (Finset.sum_congr rfl fun i _ => (integral_partSpinLabelWeight P (v i)).2).trans
        ((family_nsq f).trans hf)
    have hi := ((integrable_finsetSum Finset.univ fun i _ => he i).add
      (hm.mul_const A)).add ((integrable_finsetSum Finset.univ fun i _ => hl i).const_mul B)
    rw [fullCellMean,← integral_const_mul]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_) hi
      (Filter.Eventually.of_forall fun ω => ?_)).trans_eq ?_
    · refine mul_nonneg (mul_pos hcT hc₀).le (mul_nonneg (mass_nonneg ..)
        (Finset.sum_nonneg fun _ _ => ?_))
      split
      · exact add_nonneg zero_le_one (Pair.localTrace_nonneg ..)
      exact le_rfl
    · have h := cut_budget hR hw hwR hη hcT hc₀ hk hk0 hcb (raw P f ω) rfl (Ω P ω)
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left h (mass_nonneg P f ω)).trans_eq ?_
      change mass P f ω * ((cutPair P f (Ω P ω) ω).excess W R μ Finset.univ +
        A + B * (raw P f ω).localTrace (Ω P ω)ᶜ) = _
      rw [mul_add,mul_add,mul_left_comm (mass P f ω) B,
        (cut_weighted P f (Ω P ω) ω).excess,(raw_weighted P f ω).trace]
      rfl
    · have hE : Integrable (fun ω => ∑ i, E P i ω) ν := integrable_finsetSum _ fun i _ => he i
      have hV : Integrable (fun ω => ∑ i, V P i ω) ν := integrable_finsetSum _ fun i _ => hl i
      have hEA : Integrable (fun ω => (∑ i, E P i ω) + mass P f ω * A) ν :=
        hE.add (hm.mul_const A)
      simp only [Pi.add_apply,Pi.mul_apply]
      rw [integral_add hEA (hV.const_mul B),integral_add hE (hm.mul_const A),
        integral_mul_const,hn,one_mul,integral_const_mul,
        integral_finsetSum _ fun i _ => he i,integral_finsetSum _ fun i _ => hl i]
  have h := π.mean_le fun P _ => ha P
  rw [Law.mean_scale,Law.mean_add,Law.mean_add,Law.mean_const,Law.mean_scale,
    Law.mean_sum,Law.mean_sum] at h
  exact h

end PlanarCost

end ExactHubbard.Coherent
