-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RotationCovariant
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {A B : Family d L} {T : ℕ → Family d L}

lemma Hermitian.diff (ha : Hermitian A) (hb : Hermitian B) : Hermitian (A-B) :=
  fun S => (ha S).sub (hb S)

lemma Hermitian.diagonal (ha : Hermitian A) : Hermitian (diag A) :=
  fun S => pinchDoublons_isSymmetric S (ha S)

lemma Hermitian.high (ha : Hermitian A) : Hermitian (high A) :=
  ha.diff ha.diagonal

lemma Hermitian.real (ha : Hermitian A) (c : ℝ) : Hermitian ((c:ℂ) • A) :=
  fun S => LinearMap.IsSymmetric.smul (Complex.conj_ofReal _) (ha S)

lemma Hermitian.bracket (ha : ∀ S, LinearMap.adjoint (A S) = -(A S)) (hb : Hermitian B) :
    Hermitian (bracket A B) := by
  intro S
  refine LinearMap.isSymmetric_sum _ fun X _ => LinearMap.isSymmetric_sum _ fun Y _ => ?_
  split
  · have hx : LinearMap.adjoint (A X * B Y - B Y * A X) = A X * B Y - B Y * A X := by
      rw [← LinearMap.star_eq_adjoint,star_sub,star_mul,star_mul,LinearMap.star_eq_adjoint,
        LinearMap.star_eq_adjoint,ha,adjoint_eq_of_isSymmetric (hb Y),mul_neg,neg_mul]
      abel
    intro u v
    rw [← LinearMap.adjoint_inner_right,hx]
  · exact LinearMap.IsSymmetric.zero

lemma Hermitian.power (ha : ∀ S, LinearMap.adjoint (A S) = -(A S)) (hb : Hermitian B) (k : ℕ) :
    Hermitian (adPower A B k) := by
  induction k with
  | zero => exact hb
  | succ _ ih => exact ih.bracket ha

lemma Hermitian.term (ha : Hermitian A) (U : ℝ) (k : ℕ) : Hermitian (stepTerm U A k) := by
  have h := (Hermitian.power (generator_skew (U := U) ha) ha k).real (k.factorial:ℝ)⁻¹
  have h' := (Hermitian.power (generator_skew (U := U) ha) ha.high k).real ((k+1).factorial:ℝ)⁻¹
  push_cast at h h'
  exact h.diff h'

lemma SumsTo.hermitian (hs : SumsTo T A) (ht : ∀ k, Hermitian (T k)) : Hermitian A := by
  intro S ψ χ
  have h := ((hs.applied S ψ).inner tendsto_const_nhds :
    Tendsto (fun s : Finset ℕ => ⟪∑ i ∈ s, T i S ψ, χ⟫_ℂ) atTop (𝓝 ⟪A S ψ,χ⟫_ℂ))
  have h' := (tendsto_const_nhds.inner (hs.applied S χ) :
    Tendsto (fun s : Finset ℕ => ⟪ψ, ∑ i ∈ s, T i S χ⟫_ℂ) atTop (𝓝 ⟪ψ,A S χ⟫_ℂ))
  have he (i : ℕ) : ⟪T i S ψ,χ⟫_ℂ = ⟪ψ,T i S χ⟫_ℂ := ht i S ψ χ
  simp only [sum_inner,he] at h
  simp only [inner_sum] at h'
  exact tendsto_nhds_unique h h'

structure Regular (A : Family d L) : Prop where
  support : SupportedFamily A
  symm : Hermitian A
  trans : Covariant A

lemma regular_hops (d : Dim) (L : ℕ) [NeZero L] : Regular (hops : Family d L) :=
  ⟨hop_family d L,hops_isSymmetric,covariant_hops⟩

lemma Regular.rotate (ha : Regular A) {κ κ' U : ℝ} (hκ' : 0 ≤ κ') (hκ : κ' < κ)
    (hr : stepRate κ κ' U A ≤ 1/2) : Regular (rotate U A) := by
  have h := rotation_sums ha.support hκ' hκ hr
  exact ⟨rotation_supported ha.support hκ' hκ hr,h.hermitian (ha.symm.term _),h.covariant (ha.trans.term _)⟩

end BeforeCut

end FixedU
