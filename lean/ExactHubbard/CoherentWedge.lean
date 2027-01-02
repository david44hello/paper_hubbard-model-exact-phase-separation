-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Sign
public import WeakExchange.JointStateFermion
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

def phase (n : ℤ) : ℂ := (-1:ℂ)^n

lemma phase_unit (n : ℤ) : conj (phase n) * phase n = 1 := by
  unfold phase
  rw [map_zpow₀,map_neg,map_one,← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0),
    ← two_mul,zpow_mul]
  norm_num

lemma phase_sum (n m : ℤ) : phase (n+m) = phase n * phase m :=
  zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0) _ _

lemma phase_pair (q : ℤ) (h d : ℕ) :
    phase (q*h) * phase (q*d) = phase (q*((h:ℤ)-d)) := corrected_sign q h d

/-- Each configuration of the first interior has signed charge a.
The first exterior contains only holes as defects, so its occupation
number on the support is q-a. -/
def ExteriorCount (q a : ℤ) (u : Fock α) : Prop :=
  ∀ Y, u Y ≠ 0 → (Y.card : ℤ) + a = q

omit [DecidableEq α] in
lemma exterior_parity {q a : ℤ} {u : Fock α} (h : ExteriorCount q a u) (k : ℕ) :
    parityPow k u = phase ((q-a)*k) • u := by
  ext Y
  rw [parityPow_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases he : u Y = 0
  · simp [he]
  have hh : q-a = Y.card := by linarith only [h Y he]
  rw [hh,phase,← Nat.cast_mul,zpow_natCast]

/-- The first two exterior waves are wedged with a sea vector,
then the three-channel isometry is applied. The second interior
carries k holes and l doubly occupied sites. -/
def joined (V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (q : ℤ) (k l : ℕ) (u : Fock α) (v : Fock β) :=
  phase (q*l) • secondQuant V (fockWedge (fockWedge (parityPow k u) v) w)

def rightFirst (V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (q a : ℤ) (k l : ℕ) (u : Fock α) (v : Fock β) :=
  phase (a*k) • joined V w q k l u v

variable {V : Matrix δ ((α ⊕ β) ⊕ γ) ℂ} {w : Fock γ} {q a : ℤ}

lemma right_formula {u : Fock α} (h : ExteriorCount q a u) (k l : ℕ) (v : Fock β) :
    rightFirst V w q a k l u v = phase (q*((k:ℤ)-l)) •
      secondQuant V (fockWedge (fockWedge u v) w) := by
  have hh : phase (a*k) * (phase (q*l) * phase ((q-a)*k)) = phase (q*((k:ℤ)-l)) := by
    rw [← phase_pair,← phase_sum,← phase_sum,← phase_sum]
    congr 1; ring
  rw [rightFirst,joined,exterior_parity h,fockWedge_smul_left,fockWedge_smul_left,
    map_smul,smul_smul,smul_smul,mul_assoc,hh]

lemma left_entry (hV : Vᴴ * V = 1) (hw : ‖w‖ = 1) (q : ℤ) (k l : ℕ)
    (u u' : Fock α) (v : Fock β) :
    ⟪joined V w q k l u v,joined V w q k l u' v⟫_ℂ =
      ⟪u,u'⟫_ℂ * (‖v‖:ℂ)^2 := by
  rw [joined,joined,inner_smul_left,inner_smul_right,← mul_assoc,phase_unit,one_mul,
    secondQuant_inner hV,fockWedge_inner,fockWedge_inner,parityPow_inner,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hw]
  simp

lemma right_entry (hV : Vᴴ * V = 1) (hw : ‖w‖ = 1)
    {u : Fock α} (hu : ExteriorCount q a u)
    {k l k' l' : ℕ} (hcharge : (k:ℤ)-l = (k':ℤ)-l') (v v' : Fock β) :
    ⟪rightFirst V w q a k l u v,rightFirst V w q a k' l' u v'⟫_ℂ =
      (‖u‖:ℂ)^2 * ⟪v,v'⟫_ℂ := by
  rw [right_formula hu,right_formula hu,hcharge,inner_smul_left,inner_smul_right,
    ← mul_assoc,phase_unit,one_mul,secondQuant_inner hV,fockWedge_inner,fockWedge_inner,
    inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hw]
  simp

end ExactHubbard.Coherent
