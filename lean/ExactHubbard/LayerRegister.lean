-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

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

variable {d : Dim} {L : ℕ} [NeZero L] {δ ζ : Type} [Fintype δ] [Fintype ζ]
  {S A : SetOfSites d L} {g : Occupation d L → ℝ} {T : Op d L}

/-- Isometric spin and register assignment for the layer Aᶜ.
The unoccupied modes of the output are retained in the index ζ. -/
structure LayerMap (A : SetOfSites d L) (δ ζ : Type) [Fintype δ] [Fintype ζ] where
  act : Fock δ → Occupation d L → EuclideanSpace ℂ ζ
  iso : ∀ u v, ∑ Y, ⟪act u Y, act v Y⟫_ℂ = ⟪u,v⟫_ℂ
  single : ∀ u Y, ∀ x ∉ A, (x,0) ∈ Y → (x,1) ∈ Y → act u Y = 0

namespace LayerMap

variable (D : LayerMap A δ ζ)

def applyTo (g : Occupation d L → ℝ) (F : Finset δ → Vec d L) (i : ζ)
    (Z : Occupation d L) : Vec d L :=
  wave (d := d) (Swap.sites A) g (fun X Y => D.act (WithLp.toLp 2 (fun j => F j X)) Y) i Z

lemma retained (hg : Order A g) (F : Finset δ → Vec d L) (hs : S ⊆ A)
    (ht : LocalOn S T) :
    (∑ i, ∑ Z, expect T (D.applyTo g F i Z)) = ∑ j, expect T (F j) := by
  have he : Swap.Natural (Swap.sites (d := d) A) g T :=
    natural_local (Swap.inside _) hg (fun x hx i => (Swap.sites_mem A x i).mpr (hs hx)) ht
  have h := wave_left hg he (fun X Y => D.act (WithLp.toLp 2 fun j => F j X) Y)
  simp_rw [D.iso] at h
  have h₂ : eval (d := d) T (fun X Y =>
      ⟪(WithLp.toLp 2 (fun j => F j X) : Fock δ),WithLp.toLp 2 (fun j => F j Y)⟫_ℂ) =
      ∑ j, ⟪F j,T (F j)⟫_ℂ := by
    simp_rw [eval_vector (d := d) T]
    rw [eval_sum]
    simp only [PiLp.inner_apply]
  have h₃ := congrArg Complex.re (h.trans h₂)
  simp only [Complex.re_sum] at h₃
  exact h₃

lemma double_zero (F : Finset δ → Vec d L) (g : Occupation d L → ℝ) (i : ζ) (Z : Occupation d L)
    {x : V d L} (hx : x ∉ A) :
    doubleOp x (D.applyTo g F i Z) = 0 := by
  ext X
  rw [double_apply (d := d)]
  split
  · rename_i hh
    have hn (j : Fin 2) : (x,j) ∈ Swap.patch (Swap.sites (d := d) A) Z X :=
      by
        simp only [Swap.patch_mem,Swap.sites_mem,hx,ite_false]
        fin_cases j
        · exact hh.1
        · exact hh.2
    simp only [applyTo,wave,cross,WithLp.ofLp_toLp,D.single _ _ x hx (hn 0) (hn 1),
      PiLp.zero_apply,mul_zero]
  rfl

end LayerMap

end ExactHubbard.Coherent
