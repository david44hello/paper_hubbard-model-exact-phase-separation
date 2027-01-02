-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExteriorBasis
public import ExactHubbard.ReadTrace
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

open MeasureTheory HubbardDoping.Body HubbardDoping.Spin
variable {d : Dim} {L : ℕ} [NeZero L] {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : SetOfSites d L} {g : Occupation d L → ℝ}
  {σ : Occupation d L → ℂ} {T : Op d L}

lemma rows_gram (A : SetOfSites d L) (g : Occupation d L → ℝ)
    (hσ : ∀ Y, conj (σ Y) * σ Y = 1) (f : Ensemble d L) :
    rowGram (d := d) (rows A g σ f) =
      fun X Y => ∑ i, ⟪separate A g (f.v i) X,separate A g (f.v i) Y⟫_ℂ := by
  funext X Y
  rw [rowGram,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ =>
    encode_inner A σ hσ (separate A g (f.v i) X) (separate A g (f.v i) Y)

lemma rows_eval (hg : Order A g) (hσ : ∀ Y, conj (σ Y) * σ Y = 1)
    (f : Ensemble d L) (ht : LocalOn A T) :
    (eval (d := d) T (rowGram (d := d) (rows A g σ f))).re = f.avg T := by
  rw [rows_gram A g hσ,← eval_sum T (fun i X Y =>
    ⟪separate A g (f.v i) X,separate A g (f.v i) Y⟫_ℂ)]
  simp_rw [fun i => split_trace hg (f.v i) ht,Complex.re_sum]
  rfl

theorem measured_unit (hg : Order A g) (hσ : ∀ Y, conj (σ Y) * σ Y = 1)
    (f : Ensemble d L) (cell : ↥Aᶜ → ι) :
    Integrable (fun ω => mass (readout cell (rows A g σ f) ω)) (allMeasure ↥Aᶜ ι) ∧
    (∫ ω, mass (readout cell (rows A g σ f) ω) ∂allMeasure ↥Aᶜ ι) = 1 := by
  obtain ⟨hi,h⟩ := read_mass cell (rows A g σ f)
  rw [rows_eval hg hσ f .one] at h
  simp only [Ensemble.avg,expect_one (d := d),f.unit] at h
  exact ⟨hi,h⟩

theorem measured_local (hg : Order A g) (hσ : ∀ Y, conj (σ Y) * σ Y = 1)
    (f : Ensemble d L) (cell : ↥Aᶜ → ι) (ht : LocalOn A T) :
    let U := fun ω => split (d := d) A (readout cell (rows A g σ f) ω)
    Integrable (fun ω => (eval (d := d) T (gram (U ω))).re) (allMeasure ↥Aᶜ ι) ∧
    (∫ ω, (eval (d := d) T (gram (U ω))).re ∂allMeasure ↥Aᶜ ι) = f.avg T := by
  intro U
  obtain ⟨hi,h⟩ := read_split cell (rows A g σ f) A ht
  refine ⟨hi.re,?_⟩
  rw [← rows_eval hg hσ f ht,← h]
  exact integral_re hi

end ExactHubbard.Coherent
