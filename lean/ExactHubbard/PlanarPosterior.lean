-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarSum
public import ExactHubbard.SpinTable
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
open WeakExchange.ReadingMatch FixedU.Marginal
variable {p l q n : ℕ} [NeZero p] {R μ τ δ w η : ℝ}
    {W : Window} {K : Cells .d2 L R w} {F : Family (Fin n) L}
    {Z : Region .d2 L}

abbrev Labels (L p : ℕ) := CellIndex .d2 p → Label (Sites .d2 L)

variable (P : PartDraw .d2 L p l) (F : Family (Fin n) L) (ω : Labels L p)

def holeMean (v : Region .d2 L → ℝ) :=
  (∑ i, ∑ X, v X * ‖partLabelAmp P (coord F i) ω X‖^2) / mass P F ω

def holeLaw (hp : 0 < mass P F ω) : Law (Region .d2 L) where
  weight X := (∑ i, ‖partLabelAmp P (coord F i) ω X‖^2) / mass P F ω
  nonnegative _ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp.le
  total := by
    rw [← Finset.sum_div,Finset.sum_comm]
    exact div_self hp.ne'

lemma mean_holeLaw (hp : 0 < mass P F ω) (v : Region .d2 L → ℝ) :
    (holeLaw P F ω hp).mean v = holeMean P F ω v := by
  simp only [Law.mean,holeLaw,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul,holeMean]
  rw [Finset.sum_comm]
  simp only [mul_comm (v _)]

lemma mass_holeMean (v : Region .d2 L → ℝ) :
    mass P F ω * holeMean P F ω v = ∑ i, ∑ X, v X * ‖partLabelAmp P (coord F i) ω X‖^2 := by
  unfold holeMean
  by_cases hz : mass P F ω = 0
  · have hi (i) : partSpinLabelWeight P (coord F i) ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => partSpinLabelWeight_nonneg ..)).mp
        hz i (Finset.mem_univ i)
    have hx (i) (X) : ‖partLabelAmp P (coord F i) ω X‖^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (hi i) X (Finset.mem_univ X)
    simp [hz,hx]
  exact mul_div_cancel₀ _ hz

lemma integral_holeMean (v : Region .d2 L → ℝ) :
    let ν := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => mass P F ω * holeMean P F ω v) ν ∧
      (∫ ω, mass P F ω * holeMean P F ω v ∂ν) = ∑ i, ∑ a, v (holes a) * ‖coord F i a‖^2 := by
  intro ν
  simp_rw [mass_holeMean]
  have h := fun i => integral_partLabelAmp_holes_expect P (coord F i) v
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1,?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_congr rfl fun i _ => (h i).2

lemma post_trace (u : Sites .d2 L → ℝ) :
    mass P F ω * Absorb.weightedTrace (raw P F ω) u =
      ∑ i, ∑ X, (∑ x ∈ X, u x) * ‖partLabelAmp P (coord F i) ω X‖^2 := by
  have ht (x : Sites .d2 L) := (raw_weighted P F ω).trace {x}
  simp only [WeakExchange.Pair.localTrace,Finset.sum_singleton] at ht
  unfold Absorb.weightedTrace
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (mass P F ω) (u _) _,ht,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (u _) (partSpinLabelWeight ..),← Finset.mul_sum]
  exact partSpinLabelWeight_mul_partRawPair_trace P (coord F i) ω u

def spinRow (τ : ℝ) (hp : 0 < mass P F ω) : SpinRow .d2 L where
  raw := raw P F ω
  low := partNoReadRegion τ P Finset.univ ω
  post := holeLaw P F ω hp
  full := rfl
  count := by
    intro q D R a
    have he : (holeLaw P F ω hp).mean (blockCount (D.χ a)) =
        Absorb.weightedTrace (raw P F ω) (fun x => D.χ a x ^ 2) := by
      rw [mean_holeLaw,holeMean,div_eq_iff hp.ne',mul_comm]
      exact (post_trace P F ω (fun x => D.χ a x ^ 2)).symm
    rw [Absorb.cubeOcc,← he]
    simp only [Law.mean,mul_div_assoc,Finset.sum_div]

end PlanarCost

end ExactHubbard.Coherent
