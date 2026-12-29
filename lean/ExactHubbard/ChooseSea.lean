-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JointForm
public import ExactHubbard.SurfaceTrial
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

open scoped ComplexOrder
open HubbardDoping.Spin HubbardTexture
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {P : SetOfSites d L}
    {ι κ ξ : Type} [Fintype ι] [Fintype κ] [Fintype ξ]
    (h : Disjoint A B) (ε : V d L → Bool)
    (u : ι → Occupation d L → Fock ↥Aᶜ) (v : κ → Occupation d L → Fock ↥Bᶜ)
    {T₁ : Matrix ↥(layer A B) ↥Aᶜ ℂ} (h₁ : (1-T₁*T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer A B) ↥Bᶜ ℂ} (h₂ : (1-T₂*T₂ᴴ).PosSemidef)
    {φ φ' ψ : V d L → ℝ}
    (hw : ∀ z ∈ layer A B, φ z ^ 2 + ψ z ^ 2 + φ' z ^ 2 ≤ 1)
    {γ : Matrix ↥(layer A B) ↥(layer A B) ℂ}
    (hγ : γ.PosSemidef) (hγ' : (1-γ).PosSemidef)
    (hP : P ⊆ layer A B) (h₀ : ∀ z ∈ P, φ z = 0 ∧ φ' z = 0 ∧ ψ z = 0)
    (χ : Cfg ↥P → EuclideanSpace ℂ ξ) (z : V d L → Spinor)
    (i₀ : ξ) (hχ : (∑ σ, ‖χ σ‖ ^ 2) = 1)
    (hz : ∀ x ∈ layer A B, x ∉ P → sq2 (z x) = 1)

set_option maxHeartbeats 1400000 in
include h₀ in
lemma choose_sea {ι' κ' : Type} [Fintype ι'] [Fintype κ']
    {x : ι' → SideRow A} {y : κ' → SideRow B}
    (hx : SameForm (localRows A (interiorSign (d := d) ε 1 A) u) x)
    (hy : SameForm (localRows B (interiorSign (d := d) ε (prefixSign (d := d) A) B) v) y)
    (R m : ℝ) :
    ∃ S : Finset ↥(layer A B),
      measuredSurface (layerDefectIso h₁ h₂ φ φ' ψ hw) (seaDet (seaInput hγ hγ') S)
        (assigned h ε hP χ z i₀ hχ hz) u v R m (wholeGauge h ε) ≤
      increment d A B R m (jointWaveFixed h x y h₁ h₂ φ φ' ψ hw hγ hγ' P χ z) := by
  rw [← joint_form h h₁ h₂ hw hγ hγ' χ z hx hy R m,
    ← projectedJoint,sea_sum h ε u v h₁ h₂ hw hγ hγ' hP h₀ χ z i₀ hχ hz]
  exact (TruncatedPair.Law.exists_le_mean _ _).imp fun _ ht => ht.2

open MeasureTheory

lemma Represents.sectors {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {f : Ensemble d L}
    {U : Ω → ι → Occupation d L → Fock ↥Aᶜ} (hu : Represents ν A f U) :
    Represents ν A f (fun ω => split (d := d) A (U ω)) := by
  constructor
  · simp only [split_mass]
    exact hu.imass
  · simp only [split_mass]
    exact hu.unit
  intro T ht
  simp only [fun ω => split_eval A (U ω) ht]
  exact hu.local_mean T ht

end ExactHubbard.Coherent
