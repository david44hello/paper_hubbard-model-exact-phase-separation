-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExchangeFiber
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

open HubbardCoexistence.Phys.Measurement Reading MeasureTheory
open HubbardDoping.Body HubbardDoping.Spin
variable {d : Dim} {L : ℕ} [NeZero L] {A : Region d L}
    {τ : ℝ} {P : Finset (Region d L)} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hτ : 0 < τ) (hp : (P : Set (Region d L)).PairwiseDisjoint id) (ha : ∀ D ∈ P, D ⊆ Aᶜ)

variable (cell : ↥Aᶜ → ι) (u : κ → Occupation d L → ExtRow A)

def afterRead (s : ReadOutcome d L τ P) (i : κ) (X : Occupation d L) :=
  readExterior A s (u i X)

def instrument (ω : ReadSpace A τ P ι) := readout cell (afterRead u ω.1) ω.2

include hτ hp ha in
lemma after_gram :
    (fun X Y => ∑ s : ReadOutcome d L τ P, rowGram (d := d) (afterRead u s) X Y) =
      rowGram (d := d) u := by
  funext X Y
  unfold rowGram
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => exterior_inner hτ hp ha (u i X) (u i Y)

include hτ hp ha in
theorem instrument_eval (T : Op d L) :
    Integrable (fun ω => (eval (d := d) T (gram (instrument cell u ω))).re)
      (readMeasure A τ P ι) ∧
    (∫ ω, (eval (d := d) T (gram (instrument cell u ω))).re ∂readMeasure A τ P ι) =
      (eval (d := d) T (rowGram (d := d) u)).re := by
  have := partialLabelMeasure_sigma A ι
  have hh (s : ReadOutcome d L τ P) := read_eval cell (afterRead u s) T
  have hi : Integrable (fun ω => (eval (d := d) T (gram (instrument cell u ω))).re)
      (readMeasure A τ P ι) := integrable_read_prod fun s => (hh s).1.re
  refine ⟨hi,?_⟩
  unfold readMeasure at hi ⊢
  rw [integral_prod _ hi,integral_count,← after_gram hτ hp ha u,
    ← eval_sum T (fun s : ReadOutcome d L τ P => rowGram (d := d) (afterRead u s)),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← (hh s).2]
  exact integral_re (hh s).1

include hτ hp ha in
theorem instrument_represents {f : Ensemble d L}
    (hu : ∀ T : Op d L, LocalOn A T → (eval (d := d) T (rowGram (d := d) u)).re = f.avg T) :
    Represents (readMeasure A τ P ι) A f (instrument cell u) := by
  have hm := instrument_eval hτ hp ha cell u 1
  simp_rw [eval_id,hu 1 .one,Ensemble.avg,expect_one (d := d),f.unit] at hm
  refine ⟨hm.1,hm.2,fun T ht => ?_⟩
  have he := instrument_eval hτ hp ha cell u T
  exact ⟨he.1,he.2.trans (hu T ht)⟩

end ExactHubbard.Coherent
