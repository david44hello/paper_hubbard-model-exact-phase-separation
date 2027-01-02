-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LocalTrace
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

variable {α β γ δ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Fock γ} {q a a' : ℤ}

/-- Pass the second signed charge across the first interior. This is
the block order with both interiors before the layer. -/
def block (V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (q a : ℤ) (k l : ℕ) (u : Fock α) (v : Fock β) :=
  phase (-(a*((k:ℤ)-l))) • rightFirst V w q a k l u v

lemma block_raw (k l : ℕ) (u : Fock α) (v : Fock β) :
    block V w q a k l u v = phase ((q+a)*l) •
      secondQuant V (fockWedge (fockWedge (parityPow k u) v) w) := by
  rw [block,rightFirst,joined,smul_smul,smul_smul,← phase_sum,← phase_sum]
  have he : -(a*((k:ℤ)-l))+a*k+q*l = (q+a)*l := by ring
  rw [he]

omit [DecidableEq α] in
lemma cross_sector {u u' : Fock α} (hu : ExteriorCount q a u)
    (hu' : ExteriorCount q a' u') (hne : a ≠ a') :
    ⟪u,u'⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun Y _ => ?_
  by_cases hv : u Y = 0
  · rw [hv,inner_zero_left]
  have he : u' Y = 0 := by
    by_contra hh
    exact hne (by linarith only [hu Y hv,hu' Y hh])
  rw [he,inner_zero_right]

lemma block_left (hV : Vᴴ * V = 1) (hw : ‖w‖ = 1) {u u' : Fock α}
    (hu : ExteriorCount q a u) (hu' : ExteriorCount q a' u') (k l : ℕ) (v : Fock β) :
    ⟪block V w q a k l u v,block V w q a' k l u' v⟫_ℂ =
      ⟪u,u'⟫_ℂ * (‖v‖:ℂ)^2 := by
  rw [block_raw,block_raw,inner_smul_left,inner_smul_right,← mul_assoc,
    secondQuant_inner hV,fockWedge_inner,fockWedge_inner,parityPow_inner,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hw]
  by_cases he : a = a'
  · rw [he,phase_unit]; simp
  rw [cross_sector hu hu' he]; simp

lemma block_right (hV : Vᴴ * V = 1) (hw : ‖w‖ = 1) {u : Fock α}
    (hu : ExteriorCount q a u) {k l k' l' : ℕ} (h : (k:ℤ)-l = (k':ℤ)-l')
    (v v' : Fock β) :
    ⟪block V w q a k l u v,block V w q a k' l' u v'⟫_ℂ =
      (‖u‖:ℂ)^2 * ⟪v,v'⟫_ℂ := by
  rw [block,block,h,inner_smul_left,inner_smul_right,← mul_assoc,phase_unit,one_mul,
    right_entry hV hw hu h]

/-- After removing the down electrons of the second interior,
the two signs combine into a phase constant on each record. -/
lemma erase_phase {n m : ℕ} (ha : a = (n:ℤ)-m) (q : ℤ) (l : ℕ) :
    phase ((q+a)*l) * phase ((m:ℤ)*l) = phase ((q+n)*l) := by
  rw [← phase_sum,ha]
  congr 1; ring

end ExactHubbard.Coherent
