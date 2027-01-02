-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JointAmplitude
public import ExactHubbard.SurfaceRegister
public import WeakExchange.TruncatedPair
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

abbrev SeaIdx (A B : SetOfSites d L) (ι κ ξ : Type) :=
  Finset ↥(layer A B) × ι × κ × (Finset (residual A B) × ξ) × ↥B.powerset × ↥A.powerset

def seaIndex (A B : SetOfSites d L) (ι κ ξ : Type) :
    SeaIdx (d := d) A B ι κ ξ ≃ JointAuxIdx d L A B (ι × ↥A.powerset) (κ × ↥B.powerset) ξ where
  toFun
    | (S,i,j,t,Q,E) => ((i,E),(j,Q),S,t)
  invFun
    | ((i,E),(j,Q),S,t) => (S,i,j,t,Q,E)
  left_inv _ := rfl
  right_inv _ := rfl

def seaLaw {α : Type} [Fintype α] [DecidableEq α] (a : SeaInput α) : WeakExchange.Law (Finset α) :=
  ⟨seaWeight a,(sea_spec a).1,(sea_spec a).2.1⟩

set_option maxHeartbeats 1600000 in
include h₀ in
theorem sea_sum (R m : ℝ) :
    increment d A B R m (projectedJoint h ε u v h₁ h₂ hw hγ hγ' χ z) =
      (seaLaw (seaInput hγ hγ')).mean (fun S =>
        measuredSurface (layerDefectIso h₁ h₂ φ φ' ψ hw) (seaDet (seaInput hγ hγ') S)
          (assigned h ε hP χ z i₀ hχ hz) u v R m (wholeGauge h ε)) := by
  rw [increment_register,← Equiv.sum_comp (seaIndex (d := d) A B ι κ ξ),
    WeakExchange.Law.mean]
  unfold SeaIdx
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Fintype.sum_prod_type,measuredSurface,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type,Finset.mul_sum,← Finset.sum_attach B.powerset]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Finset.mul_sum,← Finset.sum_attach A.powerset]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp only [seaIndex,Equiv.coe_fn_mk,seaLaw,
    joint_amplitude h ε u v h₁ h₂ hw hγ hγ' hP h₀ χ z i₀ hχ hz]
  exact diff_scale _ R m ((sea_spec _).1 S)

end ExactHubbard.Coherent
