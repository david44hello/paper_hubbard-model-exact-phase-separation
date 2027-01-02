-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WordEval
public import FixedU.WordSpan
public import FixedU.UniformSteps
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

lemma table_finite (Ω : Type) [Finite Ω] : Finite (Words.Table Ω) := by
  have : Finite Words.Sign := Finite.of_fintype _
  unfold Words.Table
  infer_instance

theorem finite_words (d : Dim) : FiniteWords d := by
  classical
  intro S
  let O := Orbital d S
  let K := Words.Table O → Option (Words.Sign × Words.Table O)
  let : Fintype O := by unfold O Orbital; infer_instance
  let : Finite (Words.Table O) := table_finite O
  let : Finite Words.Sign := Finite.of_fintype _
  let : Finite K := by unfold K; infer_instance
  let code : Word d S → K := Words.run
  let R := Set.range code
  let : Finite R := inferInstanceAs (Finite ↥(Set.range code))
  let repr : R → Word d S := fun s => Classical.choose s.property
  let image : R → Action d := fun s => action (repr s)
  have hf : Set.Finite (Set.range image) := Set.finite_range _
  apply hf.subset
  rintro _ ⟨w,rfl⟩
  let s : R := ⟨code w,w,rfl⟩
  refine ⟨s,?_⟩
  have he : Words.run (repr s) = Words.run w := Classical.choose_spec s.property
  funext L inst x
  exact Words.eq_of_run (fun u : O => (place (d := d) x u.1.val,u.2)) he

theorem closed_limits (d : Dim) : ClosedLimits d :=
  limits_of_words (finite_words d)

theorem uniform_of_brackets {d : Dim} (h : ClosedBrackets d) : Uniform d :=
  uniform_of_compatible h (closed_limits d)

end BeforeCut

end FixedU
