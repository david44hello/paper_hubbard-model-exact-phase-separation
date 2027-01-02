-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FermionOrder
public import ExactHubbard.ExteriorMap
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

open FixedU.Swap
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P X Y : Finset ι}

omit [Fintype ι] in
lemma patch_vacuum (P X Y : Finset ι) :
    patch P Y X = ∅ ↔ X ⊆ P ∧ Disjoint Y P := by
  rw [patch,Finset.union_eq_empty,Finset.sdiff_eq_empty_iff_subset,← Finset.disjoint_iff_inter_eq_empty,
    and_comm]

omit [Fintype ι] in
lemma patch_union (hx : X ⊆ P) (hy : Disjoint Y P) : patch P X Y = X ∪ Y := by
  rw [patch,Finset.inter_eq_left.mpr hx,Finset.sdiff_eq_self_of_disjoint hy]

omit [Fintype ι] in
lemma wrong_register {Z : Finset ι} (hz : Z ≠ ∅) (P X : Finset ι) :
    ¬(patch P X Z ⊆ P ∧ Disjoint (patch P Z X) P) := by
  intro h
  have ht := (patch_vacuum P _ _).mpr h
  rw [patch_self] at ht
  exact hz ht

lemma cross_zero {F : Finset ι → Finset ι → ℂ}
    (hF : ∀ X Y, ¬(X ⊆ P ∧ Disjoint Y P) → F X Y = 0) (g : Finset ι → ℝ)
    {Z : Finset ι} (hz : Z ≠ ∅) : cross P g F Z = 0 := by
  ext X
  simp [cross,hF _ _ (wrong_register hz P X)]

lemma split_amplitude (P : Finset ι) (f : Fock ι) (X Y : Finset ι) :
    Swap.splice P (orderSign P) f (fockVac ι) Y X =
      if X ⊆ P ∧ Disjoint Y P then (orderSign P (X ∪ Y):ℂ) * f (X ∪ Y) else 0 := by
  simp only [Swap.splice,WithLp.ofLp_toLp,fockVac_apply,patch_vacuum]
  split
  · rename_i h
    rw [patch_union h.1 h.2,order_pure (P := P) (Or.inl h.1),(patch_vacuum P X Y).mpr h]
    have he : (orderSign P ∅:ℂ) * orderSign P ∅ = 1 := by
      rw [← Complex.ofReal_mul,order_sq,Complex.ofReal_one]
    linear_combination ((orderSign P (X ∪ Y):ℂ) * f (X ∪ Y)) * he
  simp

variable {d : Dim} {L : ℕ} [NeZero L] {A : SetOfSites d L}

lemma separate_formula (ψ : Vec d L) (X Y : Occupation d L) :
    Coherent.separate A (orderSign (sites A)) ψ X Y =
      if X ⊆ sites A ∧ Disjoint Y (sites A) then
        (orderSign (sites A) (X ∪ Y):ℂ) * ψ (X ∪ Y) else 0 :=
  split_amplitude (sites A) ψ X Y

end ExactHubbard.Coherent
