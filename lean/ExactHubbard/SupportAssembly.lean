-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.InteriorSupport
public import ExactHubbard.TripleAmplitude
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

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
    {α β γ δ η ξ ι κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype η] [DecidableEq η]
    [Fintype ξ] [Fintype ι] [Fintype κ]
    (W : Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (D : Spins (A ∪ B) δ ξ)
    (u : ι → Occupation d L → Fock α) (v : κ → Occupation d L → Fock β)

def NoInterior (C : SetOfSites d L) (D : Spins C δ ξ) : Prop :=
  ∀ Y, ¬Disjoint Y (Swap.sites (d := d) C) → D.amp Y = 0

def output (q : ι → ℤ) :=
  (D.layerMap η).insertLayer (ordered (d := d) (A ∪ B))
    (vector A B (ordered (d := d) A) W w q u v)

omit [Fintype ι] [Fintype κ] in
lemma Spins.fill_zero {C : SetOfSites d L} (P : Spins C δ ξ) (Y : Occupation d L) :
    P.fill (0 : Fock (δ ⊕ η)) Y = 0 := by
  have h := fill_smul P (0:ℂ) (0 : Fock (δ ⊕ η)) Y
  ext i
  simpa using h i

omit [Fintype ι] [Fintype κ] in
lemma output_zero_first (h : Disjoint A B) (hu : Carried A u) (hv : Carried B v)
    (q : ι → ℤ) (i : ι) (j : κ) (t : Finset η × ξ) (Z Z' : Occupation d L)
    (hz : Z ≠ ∅) :
    output W w D u v q (i,j,Z,t,Z') = 0 := by
  have he (X : Occupation d L) :
      (WithLp.toLp 2 (fun m => vector A B (ordered (d := d) A) W w q u v (i,j,m,Z) X) :
        Fock (δ ⊕ η)) = 0 := by
    ext m
    change vector A B (ordered (d := d) A) W w q u v (i,j,m,Z) X = 0
    rw [vector_zero h hu hv _ W w q i j m hz]
    rfl
  ext X
  simp only [output,LayerMap.insertLayer,LayerMap.applyTo,wave,cross,WithLp.ofLp_toLp,
    Spins.layerMap,he,Spins.fill_zero,PiLp.zero_apply,mul_zero]

omit [Fintype ι] [Fintype κ] in
lemma output_zero_last (hv : Carried B v) (hc : NoInterior (A ∪ B) D)
    (q : ι → ℤ) (i : ι) (j : κ) (t : Finset η × ξ) (Z Z' : Occupation d L)
    (hz : Z' ≠ ∅) :
    output W w D u v q (i,j,Z,t,Z') = 0 := by
  let M (X : Occupation d L) : Fock (δ ⊕ η) :=
    WithLp.toLp 2 (fun m => vector A B (ordered (d := d) A) W w q u v (i,j,m,Z) X)
  refine cross_zero (P := Swap.sites (d := d) (A ∪ B))
    (F := fun X Y => D.fill (M X) Y t) ?_ (ordered (d := d) (A ∪ B)) hz
  intro X Y h
  by_cases hx : X ⊆ Swap.sites (d := d) (A ∪ B)
  · have hy := hc Y (fun hy => h ⟨hx,hy⟩)
    simp [Spins.fill,hy]
  have he : M X = 0 := by
    ext m
    exact vector_support (u := u) A hv (ordered (d := d) A) W w q i j m Z hx
  rw [he,Spins.fill_zero]; rfl

end ExactHubbard.Coherent
