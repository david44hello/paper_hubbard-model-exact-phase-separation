-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ResidualRecipe
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace BeforeCut
variable {d : Dim} {L n r : ℕ} [NeZero L] {P Q : Series d}
  {A B : Family d L} {U c C κ : ℝ} {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}

lemma projection_symm (d : Dim) (L : ℕ) [NeZero L] :
    (projectionOp (V d L)).IsSymmetric := by
  intro φ ψ
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  change ⟪(if NoDouble X then φ X else 0),ψ X⟫_ℂ =
    ⟪φ X,(if NoDouble X then ψ X else 0)⟫_ℂ
  split <;> simp

lemma compress_symm {T : Op d L} (ht : T.IsSymmetric) :
    (compress (d := d) T).IsSymmetric := by
  intro φ ψ
  simp only [compress,Module.End.mul_apply]
  have hp := projection_symm d L
  rw [hp _ ψ,ht _ _,hp φ _]

lemma bracket_star (S : SetOfSites d L) :
    star (bracket plus minus S) = bracket plus minus S := by
  unfold bracket
  rw [star_sum,Finset.sum_comm (f := fun T F : SetOfSites d L =>
    if T ∪ F = S ∧ (T ∩ F).Nonempty then plus T * minus F - minus F * plus T else 0)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.union_comm F T,Finset.inter_comm F T]
  split
  · simp only [star_sub,star_mul,minus,LinearMap.star_eq_adjoint,LinearMap.adjoint_adjoint]
  · exact star_zero _

lemma second_symm (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    Hermitian (second d L U) := by
  intro S
  rw [second,Pi.add_apply,Pi.smul_apply]
  apply (localDecomposition_vZero_explicit.symm S).add
  apply LinearMap.IsSymmetric.smul (Complex.conj_ofReal _)
  intro φ ψ
  have h : LinearMap.adjoint (bracket plus minus S) = bracket plus minus S :=
    bracket_star S
  rw [← LinearMap.adjoint_inner_right,h]

lemma compress_on_sector {T : Op d L} (h : Commute (D d L) T)
    {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) : compress (d := d) T ψ = T ψ := by
  have hc : Charge (d := d) 0 ψ := by
    intro X hX
    apply hp X
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hX)
    exact fun he => he x (Finset.mem_filter.mp hx).2
  rw [compress,Module.End.mul_apply,Module.End.mul_apply,projectionOp_eq_self hp]
  exact projectionOp_eq_self (charge_zero_projected (charge_preserved h hc))

lemma keep_second (hr : 3 ≤ r) (U : ℝ) :
    keep r (second d L U) = second d L U := by
  funext S
  unfold keep
  split
  · rfl
  · exact (second_large U (by omega : 3 < S.card)).symm

theorem Dressed.compressed (hd : Dressed Y A B U c C κ n)
    (hr : 3 ≤ r) {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    (cutRotation Y A r).W ψ =
      compress (d := d) (total (second d L U)) ψ +
      (∑ S : SetOfSites d L, compress (d := d) (keep r (A - second d L U) S)) ψ := by
  have hcomm : Commute (D d L) (total (keep r A)) := by
    refine Commute.sum_right _ _ _ fun S _ => ?_
    unfold keep
    split
    · exact commute_D_of_local (hd.terms.1 S).2.1 (hd.diagonal S)
    · exact Commute.zero_right _
  change total (keep r A) ψ = _
  rw [← compress_on_sector hcomm hp,← compress_sum,← LinearMap.add_apply,← compress_add]
  have hadd : total (keep r A) = total (second d L U) +
      ∑ S, keep r (A - second d L U) S := by
    conv_rhs => lhs; rw [← keep_second hr]
    rw [total,total,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [keep,Pi.sub_apply]
    split <;> abel
  rw [hadd]

end BeforeCut

end FixedU
