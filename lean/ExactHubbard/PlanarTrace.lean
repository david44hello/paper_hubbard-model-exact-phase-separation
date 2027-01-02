-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarTile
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
variable {p l q n : ℕ} [NeZero p] {R μ m τ δ w η b cT cp c₀ C₂ ξ : ℝ}
    {D : WeakExchange.Grid .d2 L q} {W : Window} {K : Cells .d2 L R w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

open WeakExchange.ReadingMatch FixedU.Marginal

def traceAt (P : PartDraw .d2 L p l) (f : Family (Fin n) L) (Y : Region .d2 L) :=
  ∫ ω, mass P f ω * (raw P f ω).localTrace Y ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)

lemma trace_integral (P : PartDraw .d2 L p l) (f : Family (Fin n) L) (Y : Region .d2 L) :
    Integrable (fun ω => mass P f ω * (raw P f ω).localTrace Y)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  refine integrable_mass_bounded P f ((raw_measurable P f Y).measurable_localTrace Y)
    (M := (Y.card:ℝ)) fun ω => ?_
  rw [abs_of_nonneg (Pair.localTrace_nonneg ..)]
  exact Pair.localTrace_le_card ..

theorem mean_trace (p l : ℕ) [NeZero p] (f : Family (Fin n) L) (Y : Region .d2 L) :
    (uniformLaw (PartDraw .d2 L p l)).mean (fun P => traceAt P f Y) = occupation .d2 Y f := by
  let F := fun (P : PartDraw .d2 L p l) (i : Fin n) ω =>
    partSpinLabelWeight P (fun x => f x i) ω * (partRawPair P (fun x => f x i) ω).localTrace Y
  let ν := allMeasure (Sites .d2 L) (CellIndex .d2 p)
  have h (P : PartDraw .d2 L p l) :
      traceAt P f Y = ∑ i, ∫ ω, F P i ω ∂ν := by
    unfold traceAt
    simp_rw [fun ω => (raw_weighted P f ω).trace Y]
    refine integral_finsetSum _ fun i _ => ?_
    let g := fun x => f x i
    refine integrable_part_weighted_bounded P g ?_ (M := (Y.card:ℝ)) ?_
    · unfold Pair.localTrace
      exact Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ => by
        simpa only [partRawPair_Γ, Function.comp_def] using
          Complex.continuous_re.measurable.comp (measurable_partRawDensityMatrix P g (x, i) (x, i))
    · intro ω
      rw [abs_of_nonneg (Pair.localTrace_nonneg ..)]
      exact Pair.localTrace_le_card ..
  simp_rw [h]
  rw [Law.mean_sum,← Coherent.occupation_register]
  exact Finset.sum_congr rfl fun i _ => partSingleMean2D_rawPair_localTrace Y (fun x => f x i)

lemma bad_integral (P : PartDraw .d2 L p l) (f : Family (Fin n) L) (Y : Region .d2 L)
    (K : Cells .d2 L R w) (τ η : ℝ) :
    Integrable (fun ω => mass P f ω *
      untruncBadCharge K η (partNoReadRegion τ P Finset.univ ω) (raw P f ω) Y)
      (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  simp_rw [untruncBadCharge_eq_rawBadCharge]
  unfold Cells.rawBadCharge
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun z _ => ?_
  refine integrable_part_by_region τ P Finset.univ
    (fun Ω ω => mass P f ω *
      (if (raw P f ω).badAt Ω R η (K.large z) then
        1 + (raw P f ω).localTrace (K.large z) else 0)) fun Ω => ?_
  have h := raw_measurable P f Ω
  refine integrable_mass_bounded P f
    (Measurable.ite (h.measurableSet_badAt R η (K.large z))
      (measurable_const.add (h.measurable_localTrace (K.large z))) measurable_const)
    (M := 1+((K.large z).card:ℝ)) fun ω => ?_
  split
  · rw [abs_of_nonneg (add_nonneg zero_le_one (Pair.localTrace_nonneg ..))]
    exact add_le_add le_rfl (Pair.localTrace_le_card ..)
  · rw [abs_zero]; positivity

end PlanarCost

end ExactHubbard.Coherent
