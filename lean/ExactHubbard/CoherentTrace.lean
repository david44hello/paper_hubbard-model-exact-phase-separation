-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CoherentWedge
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

variable {α β γ δ X Y ι κ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ]
    {V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Fock γ}
    {q : ι → ℤ} {a : X → ℤ} {k l : Y → ℕ}
    {u : ι → X → Fock α} {v : κ → Y → Fock β}

def mass (u : ι → X → Fock α) := ∑ i, ∑ x, ‖u i x‖^2

def gram (u : ι → X → Fock α) (x y : X) := ∑ i, ⟪u i x,u i y⟫_ℂ

def leftTrace (V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (q : ι → ℤ) (k l : Y → ℕ) (u : ι → X → Fock α) (v : κ → Y → Fock β)
    (x x' : X) :=
  ∑ i, ∑ j, ∑ y, ⟪joined V w (q i) (k y) (l y) (u i x) (v j y),
    joined V w (q i) (k y) (l y) (u i x') (v j y)⟫_ℂ

def rightTrace (V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (q : ι → ℤ) (a : X → ℤ) (k l : Y → ℕ) (u : ι → X → Fock α) (v : κ → Y → Fock β)
    (y y' : Y) :=
  ∑ j, ∑ i, ∑ x, ⟪rightFirst V w (q i) (a x) (k y) (l y) (u i x) (v j y),
    rightFirst V w (q i) (a x) (k y') (l y') (u i x) (v j y')⟫_ℂ

omit [DecidableEq α] [Fintype X] in
lemma gram_diag (u : ι → X → Fock α) (x : X) :
    gram u x x = ((∑ i, ‖u i x‖^2:ℝ):ℂ) := by
  simp only [gram,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_sum,Complex.ofReal_pow]

omit [Fintype X] in
lemma trace_left (hV : Vᴴ * V = 1) (hw : ‖w‖ = 1)
    (q : ι → ℤ) (k l : Y → ℕ) (u : ι → X → Fock α) (v : κ → Y → Fock β)
    (x x' : X) :
    leftTrace V w q k l u v x x' = gram u x x' * (mass v:ℂ) := by
  simp only [leftTrace,left_entry hV hw,gram,mass,Complex.ofReal_sum,Complex.ofReal_pow,
    ← Finset.mul_sum,← Finset.sum_mul]

omit [Fintype Y] in
lemma trace_right (hV : Vᴴ * V = 1) (hw : ‖w‖ = 1)
    (hu : ∀ i x, ExteriorCount (q i) (a x) (u i x))
    (v : κ → Y → Fock β) {y y' : Y} (h : (k y:ℤ) - l y = (k y':ℤ) - l y') :
    rightTrace V w q a k l u v y y' = (mass u:ℂ) * gram v y y' := by
  simp only [rightTrace,fun i x => right_entry hV hw (hu i x) h,gram,mass,
    Complex.ofReal_sum,Complex.ofReal_pow,← Finset.sum_mul,← Finset.mul_sum]

theorem joint_mass (hV : Vᴴ * V = 1) (hw : ‖w‖ = 1)
    (q : ι → ℤ) (k l : Y → ℕ) (u : ι → X → Fock α) (v : κ → Y → Fock β) :
    ∑ i, ∑ x, ∑ j, ∑ y, ‖joined V w (q i) (k y) (l y) (u i x) (v j y)‖^2 =
      mass u * mass v := by
  have he (i x j y) : ‖joined V w (q i) (k y) (l y) (u i x) (v j y)‖^2 =
      ‖u i x‖^2 * ‖v j y‖^2 := by
    have h := left_entry hV hw (q i) (k y) (l y) (u i x) (u i x) (v j y)
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
    simp only [RCLike.ofReal_eq_complex_ofReal] at h
    exact_mod_cast h
  simp only [he,mass,← Finset.mul_sum,← Finset.sum_mul]

end ExactHubbard.Coherent
