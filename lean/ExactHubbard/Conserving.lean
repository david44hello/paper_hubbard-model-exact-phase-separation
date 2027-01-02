-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Removal
public import ExactHubbard.Spin
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace Remove
variable {d : Dim} {L : ℕ} [NeZero L]

/-- With a fixed site selected, only the part containing a doublon in the
support enters either cross term. -/
theorem conserving_bound (S : SetOfSites d L) (A : Op d L)
    (hproj : Commute A (localDoublonProj (d := d) S 0))
    {x : V d L} (hx : x ∈ S) (ψ : Vec d L) :
    changeAt (d := d) x ψ A ≤ 4 * onorm (d := d) A * ∑ z ∈ S, expect (doubleOp z) ψ := by
  let P : Op d L := localDoublonProj (d := d) S 0
  let Q : Op d L := 1 - P
  have hQ_apply : ∀ (φ : Vec d L) (X : Occupation d L),
      Q φ X = if (S ∩ FixedU.doublons (d := d) X).card = 0 then 0 else φ X := by
    intro φ X
    change φ X - P φ X = _
    dsimp only [P]
    rw [localDoublonProj, countProj_apply]
    split_ifs <;> simp
  have hQ_symm : Q.IsSymmetric := LinearMap.IsSymmetric.one.sub (countProj_isSymmetric _ 0)
  have hAQ : Commute A Q := (Commute.one_right A).sub_right hproj
  have hd : Q (doubleOp x ψ) = doubleOp x ψ := by
    ext X
    rw [hQ_apply]
    split
    · rename_i hh
      rw [double_apply (d := d),ite_eq_right]
      intro hx'
      have hmem : x ∈ S ∩ FixedU.doublons (d := d) X :=
        Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'⟩⟩
      rw [Finset.card_eq_zero.mp hh] at hmem
      contradiction
    · rfl
  have hQ_norm : ‖Q ψ‖ ^ 2 ≤ ∑ z ∈ S, expect (doubleOp z) ψ := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [doubleOp_expect_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => ?_
    rw [hQ_apply]
    have hnn : ∀ z ∈ S, (0 : ℝ) ≤ if z ∈ FixedU.doublons (d := d) X then ‖ψ X‖ ^ 2 else 0 :=
      fun _ _ => by split_ifs <;> positivity
    by_cases h0 : (S ∩ FixedU.doublons (d := d) X).card = 0
    · rw [ite_eq_left h0, norm_zero, zero_pow two_ne_zero]
      exact Finset.sum_nonneg hnn
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      have hzS : z ∈ S := (Finset.mem_inter.mp hz).1
      have hzD : z ∈ FixedU.doublons (d := d) X := (Finset.mem_inter.mp hz).2
      rw [ite_eq_right h0]
      simpa only [ite_eq_left hzD] using Finset.single_le_sum hnn hzS
  have hD : expect (doubleOp x) ψ ≤ ∑ z ∈ S, expect (doubleOp z) ψ :=
    Finset.single_le_sum (fun y _ => doubleOp_expect_nonneg y ψ) hx
  have ha (χ : Vec d L) : Q (A χ) = A (Q χ) := LinearMap.congr_fun hAQ.symm.eq χ
  have hleft : ⟪doubleOp x ψ, A ψ⟫_ℂ = ⟪doubleOp x ψ, A (Q ψ)⟫_ℂ := by
    rw [← ha, ← hQ_symm, hd]
  have hright : ⟪ψ, A (doubleOp x ψ)⟫_ℂ = ⟪Q ψ, A (doubleOp x ψ)⟫_ℂ := by
    rw [hQ_symm,ha,hd]
  have hnorm : ‖Q ψ‖ * ‖doubleOp x ψ‖ ≤ ∑ z ∈ S, expect (doubleOp z) ψ := by
    rw [← norm_double] at hD
    nlinarith only [hD,hQ_norm,sq_nonneg (‖Q ψ‖-‖doubleOp x ψ‖)]
  have h₁ := (le_abs_self _).trans (unit_cost (d := d) A (removeDown x ψ))
  have h₂ := (le_abs_self _).trans (unit_cost (d := d) A (doubleOp x ψ))
  have h₃ := (neg_le_abs _).trans (bilin_cost (d := d) A (doubleOp x ψ) (Q ψ))
  have h₄ := (neg_le_abs _).trans (bilin_cost (d := d) A (Q ψ) (doubleOp x ψ))
  rw [norm_sq_removeDown] at h₁
  rw [norm_double] at h₂
  rw [change_expand,hleft,hright]
  have h₅ := mul_le_mul_of_nonneg_left hnorm (onorm_nonneg A)
  have h₆ := mul_le_mul_of_nonneg_left hD (onorm_nonneg A)
  unfold expect at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

lemma fixed_projector (x y : V d L) (S : SetOfSites d L) :
    Commute (singletOp x y) (localDoublonProj (d := d) S 0) := by
  let β := fun X : Occupation d L =>
    if (S ∩ FixedU.doublons (d := d) X).card = 0 then (1:ℝ) else 0
  have hn : numberOnly (d := d) β := by
    intro X Y h
    have hn (T : Occupation d L) (a : V d L) :
        a ∈ FixedU.doublons (d := d) T ↔ occupancy (d := d) T a = 2 := by
      rw [occupancy_pair]
      by_cases h₁ : (a,0) ∈ T <;> by_cases h₂ : (a,1) ∈ T <;> simp [FixedU.doublons,h₁,h₂]
    have he : FixedU.doublons (d := d) X = FixedU.doublons (d := d) Y := by
      ext a; rw [hn,hn,h a]
    simp [β,he]
  have hp : localDoublonProj (d := d) S 0 = maskOp (d := d) β := by
    ext ψ X
    rw [localDoublonProj_apply]
    change _ = (β X:ℂ)*ψ X
    unfold β
    split <;> simp
  rw [hp]
  exact singlet_commutes hn x y

end Remove

end ExactHubbard
