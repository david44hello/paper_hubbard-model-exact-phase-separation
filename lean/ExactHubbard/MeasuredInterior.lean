-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExteriorRead
public import ExactHubbard.HomogeneousTrace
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
variable {d : Dim} {L : ℕ} [NeZero L] {α ι κ : Type}
  [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] [Fintype κ]
  {A : SetOfSites d L} {g : Occupation d L → ℝ} {T : Op d L}

structure Represents {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (A : SetOfSites d L) (f : Ensemble d L) (U : Ω → κ → Occupation d L → Fock α) : Prop where
  imass : Integrable (fun ω => mass (U ω)) ν
  unit : (∫ ω, mass (U ω) ∂ν) = 1
  local_mean : ∀ T : Op d L, LocalOn A T →
    Integrable (fun ω => (eval (d := d) T (gram (U ω))).re) ν ∧
    (∫ ω, (eval (d := d) T (gram (U ω))).re ∂ν) = f.avg T

lemma represents_rows (hg : Order A g) {σ : Occupation d L → ℂ}
    (hσ : ∀ Y, conj (σ Y) * σ Y = 1) (f : Ensemble d L) (cell : ↥Aᶜ → ι) :
    Represents (allMeasure ↥Aᶜ ι) A f (readout cell (rows A g σ f)) := by
  obtain ⟨hi,he⟩ := measured_unit hg hσ f cell
  refine ⟨hi,he,fun T ht => ?_⟩
  have h := measured_local hg hσ f cell ht
  dsimp only at h
  simp_rw [fun ω => split_eval A (readout cell (rows A g σ f) ω) ht] at h
  exact h

variable {β γ δ ζ ι' Ω Ψ : Type}
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ] [Fintype ζ] [Fintype ι']
  [MeasurableSpace Ω] [MeasurableSpace Ψ]
  {ν : Measure Ω} {ρ : Measure Ψ} [SFinite ν] [SFinite ρ]
  {B : SetOfSites d L} {g' : Occupation d L → ℝ} {f f' : Ensemble d L}
  {U : Ω → κ → Occupation d L → Fock α} {V' : Ψ → ι' → Occupation d L → Fock β}
  {W : Ω × Ψ → Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Ω × Ψ → Fock γ}

def Observes {Ω : Type} [MeasurableSpace Ω] {J : Type} [Fintype J]
    (ν : Measure Ω) (A : SetOfSites d L) (f : Ensemble d L) (F : Ω → J → Vec d L) : Prop :=
  ∀ T : Op d L, LocalOn A T → Integrable (fun z => tested (d := d) T (F z)) ν ∧
    (∫ z, tested (d := d) T (F z) ∂ν) = f.avg T

/-- The isometry and assignment of layer spins may depend on both
sets of measured labels. The traces over the two retained regions
still separate, even for unnormalized outcomes of the measurements. -/
theorem measured_marginals (hu : Represents ν A f U) (hv : Represents ρ B f' V')
    (hg : Order A g) (hg' : Order (A ∪ B) g') (hd : Disjoint A B)
    (hW : ∀ z, (W z)ᴴ * W z = 1) (hw : ∀ z, ‖w z‖ = 1)
    (D : Ω × Ψ → LayerMap (A ∪ B) δ ζ) :
    let F := fun z : Ω × Ψ => assemble A B g g' (W z) (w z) (D z) (U z.1) (V' z.2)
    Observes (ν.prod ρ) A f F ∧ Observes (ν.prod ρ) B f' F ∧
      ∀ z, ∀ x ∉ A ∪ B, tested (d := d) (doubleOp x) (F z) = 0 := by
  intro F
  refine ⟨?_,?_,fun z x hx => assembled_single A B g g' (W z) (w z) (D z) (U z.1) (V' z.2) x hx⟩
  · intro T ht
    obtain ⟨hi,he⟩ := hu.local_mean T ht
    have h := independent_marginals hu.imass hv.imass hu.unit hv.unit hi hv.imass
    simp only [F,fun z => tested_left hg hg' (hW z) (hw z) (D z) (U z.1) (V' z.2) ht]
    exact ⟨h.1,h.2.2.1.trans he⟩
  · intro T ht
    obtain ⟨hi,he⟩ := hv.local_mean T ht
    have h := independent_marginals hu.imass hv.imass hu.unit hv.unit hu.imass hi
    simp only [F,fun z => tested_right hg hg' hd (hW z) (hw z) (D z) (U z.1) (V' z.2) ht]
    exact ⟨h.2.1,h.2.2.2.trans he⟩

end ExactHubbard.Coherent
