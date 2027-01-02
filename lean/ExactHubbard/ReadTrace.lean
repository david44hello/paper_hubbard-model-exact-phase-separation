-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ComplexRead
public import ExactHubbard.ExteriorMap
public import ExactHubbard.ChargeRecord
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
variable {d : Dim} {L : ℕ} [NeZero L]
  {α ι κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ]

def rowGram (u : κ → Occupation d L → TJConf α → ℂ) (X Y : Occupation d L) :=
  ∑ i, ∑ η, ⟪u i X η,u i Y η⟫_ℂ

def readout (cell : α → ι) (u : κ → Occupation d L → TJConf α → ℂ)
    (ω : ι → Label α) (i : κ) (X : Occupation d L) :=
  exteriorAmp cell (u i X) ω

variable (cell : α → ι) (u : κ → Occupation d L → TJConf α → ℂ)

omit [NeZero L] in
lemma read_matrix (X Y : Occupation d L) :
    Integrable (fun ω => gram (readout cell u ω) X Y) (allMeasure α ι) ∧
    (∫ ω, gram (readout cell u ω) X Y ∂allMeasure α ι) = rowGram (d := d) u X Y := by
  have h (i) := complex_read cell (u i X) (u i Y)
  unfold gram readout
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

theorem read_eval (T : Op d L) :
    Integrable (fun ω => eval (d := d) T (gram (readout cell u ω))) (allMeasure α ι) ∧
    (∫ ω, eval (d := d) T (gram (readout cell u ω)) ∂allMeasure α ι) =
      eval (d := d) T (rowGram (d := d) u) := by
  let A := fun X Y : Occupation d L => T (EuclideanSpace.single Y 1) X
  have h (X Y) := (read_matrix cell u X Y).1.const_mul (A X Y)
  have h' (X) := integrable_finsetSum Finset.univ fun Y _ => h X Y
  refine ⟨integrable_finsetSum _ (fun X _ => h' X),?_⟩
  unfold eval
  rw [integral_finsetSum _ (fun X _ => h' X)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [integral_finsetSum _ (fun Y _ => h X Y)]
  exact Finset.sum_congr rfl fun Y _ => by rw [integral_const_mul,(read_matrix cell u X Y).2]

lemma read_mass :
    Integrable (fun ω => mass (readout cell u ω)) (allMeasure α ι) ∧
    (∫ ω, mass (readout cell u ω) ∂allMeasure α ι) =
      (eval (d := d) 1 (rowGram (d := d) u)).re := by
  obtain ⟨hi,he⟩ := read_eval cell u 1
  simp_rw [← eval_id (d := d)]
  refine ⟨hi.re,?_⟩
  rw [← he]
  exact integral_re hi

theorem read_split (A : SetOfSites d L) {T : Op d L} (ht : LocalOn A T) :
    Integrable (fun ω => eval (d := d) T (gram (split (d := d) A (readout cell u ω))))
      (allMeasure α ι) ∧
    (∫ ω, eval (d := d) T (gram (split (d := d) A (readout cell u ω))) ∂allMeasure α ι) =
      eval (d := d) T (rowGram (d := d) u) := by
  simp_rw [fun ω => split_eval A (readout cell u ω) ht]
  exact read_eval cell u T

end ExactHubbard.Coherent
