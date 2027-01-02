-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerFill
public import ExactHubbard.SpinRegister
public import WeakExchange.JointStateCore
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

open Join Leaf
open scoped ComplexOrder
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
  {ι κ ξ : Type} [Fintype ι] [Fintype κ] [Fintype ξ]
  {f f' : Ensemble d L} {g g' : Occupation d L → ℝ}

abbrev residual (A B : SetOfSites d L) := (↥Aᶜ ⊕ ↥Bᶜ) ⊕ ↥(layer A B)

set_option maxHeartbeats 1200000 in
/-- A fixed draw of the sea and the two exterior families. The input
index is split by signed charge only. The interior doublon sets remain
coherent during the application of the layer isometry. -/
theorem three_channel
    (hd : Disjoint A B) (hg : Order A g) (hg' : Order (A ∪ B) g')
    {u : ι → Occupation d L → Fock ↥Aᶜ} {v : κ → Occupation d L → Fock ↥Bᶜ}
    (hf : Presents A f u) (hf' : Presents B f' v)
    {T₁ : Matrix ↥(layer A B) ↥Aᶜ ℂ} (h₁ : (1-T₁*T₁ᴴ).PosSemidef)
    {T₂ : Matrix ↥(layer A B) ↥Bᶜ ℂ} (h₂ : (1-T₂*T₂ᴴ).PosSemidef)
    (φ φ' ψ : V d L → ℝ)
    (hw : ∀ z ∈ layer A B, φ z ^ 2 + ψ z ^ 2 + φ' z ^ 2 ≤ 1)
    {γ : Matrix ↥(layer A B) ↥(layer A B) ℂ}
    (hγ : γ.PosSemidef) (hγ' : (1-γ).PosSemidef) (S : Finset ↥(layer A B))
    (D : Spins (A ∪ B) ↥(layer A B) ξ) :
    let W := layerDefectIso h₁ h₂ φ φ' ψ hw
    let w := seaDet (seaInput hγ hγ') S
    let F := (D.layerMap (residual A B)).insertLayer g'
      (vector A B g W w (fun i => i.2.val) (split (d := d) A u) v)
    ∃ hn : (∑ p, ‖F p‖^2) = 1,
      let Ξ := ensembleOfFamily (d := d) F hn
      Same A Ξ f ∧ Same B Ξ f' ∧ ∀ x ∉ A ∪ B, Ξ.avg (doubleOp x) = 0 := by
  exact filled_marginals (layerDefectIso_isometry h₁ h₂ φ φ' ψ hw)
    ((sea_spec (seaInput hγ hγ')).2.2.2.1 S) (split_fixed A u)
    hg hd (split_presents A u hf) hf' (D.layerMap (residual A B)) hg'

end ExactHubbard.Coherent
