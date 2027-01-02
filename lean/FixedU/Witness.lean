-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Potential
public import HubbardCoexistence.Paper.Satisfiable
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped BigOperators InnerProductSpace

/- Compactness and pure-state facts adapted from HubbardCoexistence.Paper.Satisfiable,
   Copyright (C) Dave Goel 2026--now, licensed under the Apache License 2.0.
   The sector witnesses below allow arbitrary hole count and perturbation. -/

section Existence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- On a nonzero subspace the lowest expectation is attained. -/
lemma exists_groundVector (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (hK : ∃ χ ∈ K, χ ≠ 0) : ∃ ψ, IsGroundVector A K ψ := by
  have hcont : Continuous fun ψ : Fock ι => expect A ψ := by
    have hA : Continuous A := A.continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (continuous_id.inner hA)
  have hcomp : IsCompact (Metric.sphere (0 : Fock ι) 1 ∩ K) :=
    (isCompact_sphere _ _).inter_right K.closed_of_finiteDimensional
  have hne : (Metric.sphere (0 : Fock ι) 1 ∩ K).Nonempty := by
    obtain ⟨χ, hχ, h0⟩ := hK
    have hn : ‖χ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    refine ⟨((‖χ‖⁻¹ : ℝ) : ℂ) • χ, ?_, K.smul_mem _ hχ⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hn]
  obtain ⟨ψ, ⟨h1, h2⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have h1' : ‖ψ‖ = 1 := mem_sphere_zero_iff_norm.mp h1
  have hleast : IsLeast {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re} (expect A ψ) := by
    refine ⟨⟨ψ, h2, h1', rfl⟩, ?_⟩
    rintro r ⟨χ, hχ, hχ1, rfl⟩
    exact hmin ⟨mem_sphere_zero_iff_norm.mpr hχ1, hχ⟩
  exact ⟨ψ, h2, h1', hleast.csInf_eq.symm⟩

/-- The density operator of a ground vector is a ground state. -/
lemma isGroundState_pureOp {A : Module.End ℂ (Fock ι)} {K : Submodule ℂ (Fock ι)}
    {ψ : Fock ι} (h : IsGroundVector A K ψ) : IsGroundState A K (pureOp ψ) := by
  obtain ⟨hK, h1, hE⟩ := h
  have happ : ∀ χ, pureOp ψ χ = ⟪ψ, χ⟫_ℂ • ψ := fun _ => rfl
  refine ⟨⟨fun χ χ' => ?_, fun χ => ?_⟩, ?_, ?_, ?_⟩
  · rw [happ, happ, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  · rw [happ, inner_smul_left, inner_conj_symm, inner_mul_symm_re_eq_norm]
    exact norm_nonneg _
  · rw [← one_mul (pureOp ψ), trace_mul_pureOp, Module.End.one_apply, inner_self_eq_norm_sq_to_K, h1]
    simp
  · rintro _ ⟨χ, rfl⟩
    exact K.smul_mem _ hK
  · rw [stateExpect, trace_mul_pureOp]
    exact hE

/-- The projected sectors with at most one electron per site are nonzero. -/
lemma exists_projected_vector (V : Type*) [Fintype V] [DecidableEq V] {n : ℕ}
    (hn : n ≤ Fintype.card V) :
    ∃ χ ∈ projectedSpace V ⊓ electronSector (V × Fin 2) n, χ ≠ 0 := by
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := n)
    (by simpa using hn)
  obtain ⟨S₀, hdouble, hcard⟩ : ∃ S₀ : Finset (V × Fin 2), NoDouble S₀ ∧ S₀.card = n :=
    ⟨T ×ˢ {0}, fun x hx => absurd (Finset.mem_product.mp hx.2).2 (by simp), by simp [hT]⟩
  refine ⟨EuclideanSpace.single S₀ 1, ⟨fun S hS => ?_, fun S hS => ?_⟩, ?_⟩
  · have : S ≠ S₀ := fun h => hS (h ▸ hdouble)
    simp [this]
  · have : S ≠ S₀ := fun h => hS (h ▸ hcard)
    simp [this]
  · intro h
    have := congrArg (fun ψ : Fock (V × Fin 2) => ψ S₀) h
    simp at this

end Existence


theorem projected_nonzero (d : Dim) (L h : ℕ) [NeZero L] :
    ∃ χ ∈ sectorP d L h, χ ≠ 0 := by
  apply exists_projected_vector
  simp [V, Site, torusSites]

/-- Both minima are attained, including in sectors with holes. -/
theorem ground_witness (d : Dim) (L h : ℕ) [NeZero L] (U J : ℝ) (Z : Perturbation d) :
    (∃ ρ : Op d L, IsHubbardGround d L U h ρ) ∧
    (∃ ρ : Op d L, IsGroundState (Z.ham J L) (sectorP d L h) ρ) := by
  obtain ⟨χ,hχ,h0⟩ := projected_nonzero d L h
  obtain ⟨ψ,hψ⟩ := exists_groundVector (hubbardModelOp (torusGraph d.toNat L) U)
    (sectorH d L h) ⟨χ,hχ.2,h0⟩
  obtain ⟨φ,hφ⟩ := exists_groundVector (Z.ham J L) (sectorP d L h) ⟨χ,hχ,h0⟩
  exact ⟨⟨_, isGroundState_pureOp hψ⟩, ⟨_, isGroundState_pureOp hφ⟩⟩

end FixedU
