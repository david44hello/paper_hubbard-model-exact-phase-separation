-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PairRecipe
public import FixedU.UniformProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace ComplexConjugate
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Once shapes have cardinality below the torus side, their realization
is a connected local charge-preserving term and is translation covariant. -/
lemma restrict_regular {P : Series d} (hs : Shapes P) (L : ℕ) [NeZero L] :
    Local (restrict P L) ∧ Covariant (restrict P L) := by
  have ha : Agrees P (restrict P L) := fun S h => by simp [restrict,h]
  constructor
  · intro S
    by_cases h : S.card < L
    · refine ⟨support_of_agrees hs ha h,?_⟩
      rw [ha S h]
      exact ⟨OutsideCommute.of_recipe _ _,commute_localElectrons_localTerm _ _⟩
    · rw [restrict,ite_eq_right h]
      exact ⟨fun he => False.elim (he rfl),OutsideCommute.zero _,Commute.zero_left _⟩
  · intro t u hg S
    have hc : (Spin.shiftS (d := d) t S).card = S.card := Finset.card_map _
    simp only [restrict,hc]
    split
    · exact Spin.translate_term hg _ _
    · intro ψ; ext; simp [Spin.pull_apply]

lemma restrict_agrees {P : Series d} {A : Family d L} (ha : Agrees P A) :
    restrict P L = keep (L-1) A := by
  funext S
  by_cases h : S.card < L
  · rw [restrict,ite_eq_left h,keep,ite_eq_left (by omega),ha S h]
  · rw [restrict,ite_eq_right h,keep,ite_eq_right (by have := NeZero.pos L; omega)]

lemma restrict_good {P : Series d} {A : Family d L} (hs : Shapes P)
    (ha : Agrees P A) (hh : Hermitian A) : GoodTerms (restrict P L) := by
  obtain ⟨hl,hc⟩ := restrict_regular hs L
  refine ⟨hl,?_,hc⟩
  intro S
  rw [restrict_agrees ha,keep]
  split
  · exact hh _
  · intro a b; simp

namespace Pair

lemma spin_symm (a : Fin 3) (x : V d L) : (spinOp a x).IsSymmetric := by
  intro ψ χ
  unfold spinOp
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,sum_inner,
    inner_smul_left,inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have ht : starRingEnd ℂ (pauli a τ σ / 2) = pauli a σ τ / 2 := by
    fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli,map_div₀,map_ofNat]
  rw [ht]
  congr 1
  rw [Module.End.mul_apply,Module.End.mul_apply]
  unfold create
  rw [LinearMap.adjoint_inner_left,← LinearMap.adjoint_inner_right]

lemma single_symm (x : V d L) : (singleOp x).IsSymmetric := by
  have h := siteNumber_isSymmetric (d := d) x
  intro ψ χ
  rw [singleOp, show (2 : Op d L) = 1+1 by norm_num]
  simp only [Module.End.mul_apply, LinearMap.sub_apply,LinearMap.add_apply,
    Module.End.one_apply,inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,
    map_sub,map_add]
  simp only [h ψ χ,h ψ (siteNumber x χ),h (siteNumber x ψ) χ]

lemma singlets_symm (d : Dim) (L : ℕ) [NeZero L] :
    Hermitian (singletTerm : Family d L) := by
  intro S
  by_cases h : IsBond S
  · obtain ⟨x,y,hxy,rfl⟩ := h
    rw [singletTerm_bond hxy]
    intro ψ χ
    have hop (x y : V d L) :
        ⟪singletOp x y ψ, χ⟫_ℂ = ⟪ψ, singletOp y x χ⟫_ℂ := by
      simp only [singletOp,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.sum_apply,Module.End.mul_apply,inner_sub_left,inner_sub_right,
        inner_smul_left,inner_smul_right,sum_inner,inner_sum]
      simp only [map_div₀,map_one,map_ofNat]
      rw [single_symm (d := d) x _ χ, single_symm (d := d) y ψ _]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      rw [spin_symm (d := d) a x _ χ,spin_symm (d := d) a y ψ _]
    rw [LinearMap.add_apply,LinearMap.add_apply,inner_add_left,inner_add_right,
      hop x y,hop y x,add_comm]
  · rw [singletTerm_zero h]
    intro ψ χ; simp

lemma core_symm (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Hermitian (core d L U) :=
  Hermitian.diff (fun S => localDecomposition_vZero_explicit.symm S)
    ((singlets_symm d L).real _)

lemma common_core (U : ℝ) (valid : ℕ → Prop) :
    Common valid (d := d) (fun L [NeZero L] => core d L U) :=
  ⟨coreSeries d U,core_shapes d U,fun _ _ h _ => core_agrees U h⟩

end Pair

end ExactHubbard
