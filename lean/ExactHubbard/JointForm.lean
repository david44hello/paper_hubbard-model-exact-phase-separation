-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SeaSum
public import ExactHubbard.FormEquiv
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

abbrev SideRow (A : Region d L) := TJConf ↥A → Fock ↥Aᶜ

abbrev SeaTail (A B : Region d L) (ξ : Type) :=
  Finset ↥(layer A B) × Finset (residual A B) × ξ

set_option maxHeartbeats 1600000 in
def jointEntry (a : TJConf (V d L)) (q : SeaTail A B ξ) :
    SideRow A →ₗ[ℂ] SideRow B →ₗ[ℂ] ℂ where
  toFun x :=
    { toFun := fun y => jointWaveFixed h (fun _ : Unit => x) (fun _ : Unit => y)
        h₁ h₂ φ φ' ψ hw hγ hγ' P χ z a ((),(),q)
      map_add' := by
        intro y y'
        simp only [jointWaveFixed,WithLp.ofLp_toLp,Pi.add_apply,map_add,LinearMap.add_apply,
          unwrapWedge_add]
        split <;> ring
      map_smul' := by
        intro c y
        simp only [jointWaveFixed,WithLp.ofLp_toLp,Pi.smul_apply,map_smul,LinearMap.smul_apply,
          unwrapWedge_smul,RingHom.id_apply,smul_eq_mul]
        split <;> ring }
  map_add' := by
    intro x x'
    apply LinearMap.ext
    intro y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,
      jointWaveFixed,WithLp.ofLp_toLp,Pi.add_apply,map_add,unwrapWedge_add]
    split <;> ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,
      jointWaveFixed,WithLp.ofLp_toLp,Pi.smul_apply,map_smul,unwrapWedge_smul,RingHom.id_apply,
      smul_eq_mul]
    split <;> ring

lemma joint_inner (x : ι → SideRow A) (y : κ → SideRow B) (a b : TJConf (V d L)) :
    let F := jointWaveFixed h x y h₁ h₂ φ φ' ψ hw hγ hγ' P χ z
    ⟪F a,F b⟫_ℂ = ∑ q : SeaTail A B ξ, ∑ i, ∑ j,
      ⟪jointEntry h h₁ h₂ hw hγ hγ' χ z a q (x i) (y j),
        jointEntry h h₁ h₂ hw hγ hγ' χ z b q (x i) (y j)⟫_ℂ := by
  intro F
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_comm (s := (Finset.univ : Finset (SeaTail A B ξ)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem joint_form {ι' κ' : Type} [Fintype ι'] [Fintype κ']
    {x : ι → SideRow A} {y : κ → SideRow B}
    {x' : ι' → SideRow A} {y' : κ' → SideRow B}
    (hx : SameForm x x') (hy : SameForm y y') (R m : ℝ) :
    increment d A B R m (jointWaveFixed h x y h₁ h₂ φ φ' ψ hw hγ hγ' P χ z) =
    increment d A B R m (jointWaveFixed h x' y' h₁ h₂ φ φ' ψ hw hγ hγ' P χ z) := by
  apply increment_congr
  intro a b
  rw [joint_inner,joint_inner]
  exact Finset.sum_congr rfl fun _ _ => hx.bilinear hy _ _

end ExactHubbard.Coherent
