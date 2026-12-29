-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerRegister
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

variable {d : Dim} {L : ℕ} [NeZero L] {α β ξ : Type}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Fintype ξ]
    {A : SetOfSites d L}

/-- A spin assignment is normalized separately for each hole set.
Its values may include free-spin ground-state records and signs. -/
structure Spins (A : SetOfSites d L) (α ξ : Type) [Fintype ξ] where
  holes : Occupation d L → Finset α
  amp : Occupation d L → EuclideanSpace ℂ ξ
  norm : ∀ S, (∑ Y, if holes Y = S then ‖amp Y‖^2 else 0) = 1
  single : ∀ Y, ∀ x ∉ A, (x,0) ∈ Y → (x,1) ∈ Y → amp Y = 0

namespace Spins
variable (D : Spins A α ξ)

def fill (u : Fock (α ⊕ β)) (Y : Occupation d L) : EuclideanSpace ℂ (Finset β × ξ) :=
  WithLp.toLp 2 fun t => unwrapWedge u (D.holes Y) t.1 * D.amp Y t.2

lemma group_holes (f : Finset α → ℂ) :
    (∑ Y, f (D.holes Y) * (‖D.amp Y‖:ℂ)^2) = ∑ S, f S := by
  calc
    _ = ∑ Y, ∑ S, f S * (if D.holes Y = S then (‖D.amp Y‖:ℂ)^2 else 0) := by
      simp [mul_ite]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]
      have h := congrArg Complex.ofReal (D.norm S)
      simp only [Complex.ofReal_sum,apply_ite,Complex.ofReal_pow,Complex.ofReal_zero,
        Complex.ofReal_one] at h
      rw [h,mul_one]

lemma fill_inner (u v : Fock (α ⊕ β)) (Y : Occupation d L) :
    ⟪D.fill u Y,D.fill v Y⟫_ℂ =
      (∑ T, conj (unwrapWedge u (D.holes Y) T) * unwrapWedge v (D.holes Y) T) *
      (‖D.amp Y‖:ℂ)^2 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  have h : (‖D.amp Y‖:ℂ)^2 = ∑ i, ⟪D.amp Y i,D.amp Y i⟫_ℂ := by
    rw [← PiLp.inner_apply,inner_self_eq_norm_sq_to_K]; rfl
  rw [h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fill,WithLp.ofLp_toLp,RCLike.inner_apply,map_mul]
  ring

def layerMap (β : Type) [Fintype β] [DecidableEq β] : LayerMap A (α ⊕ β) (Finset β × ξ) where
  act := D.fill
  iso := by
    intro u v
    simp_rw [D.fill_inner]
    exact (D.group_holes (fun S => ∑ T, conj (unwrapWedge u S T) *
      unwrapWedge v S T)).trans (sum_unwrapWedge_conj_mul u v)
  single := by
    intro u Y x hx ha hb
    ext i
    simp [fill,D.single Y x hx ha hb]

end Spins

end ExactHubbard.Coherent
