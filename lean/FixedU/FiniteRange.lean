-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.NormCut
public import FixedU.Physical
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L r n : ℕ} [NeZero L] {U c C κ : ℝ} {A B : Family d L}
    {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}

omit [NeZero L] in
lemma bond_card {x y : V d L} {S : SetOfSites d L}
    (he : ({x,y} : SetOfSites d L) = S) : S.card ≤ 2 := by
  rw [← he]
  exact (Finset.card_insert_le _ _).trans (by simp)

lemma zero_large {S : SetOfSites d L} (h : 2 < S.card) :
    vZeroTerm S = 0 ∧ hops S = 0 := by
  have hn (x y : V d L) : ¬ ((torusGraph d.toNat L).Adj x y ∧
      ({x,y} : SetOfSites d L) = S) := fun he => h.not_ge (bond_card he.2)
  simp [vZeroTerm,hops,hn]

lemma plus_large {S : SetOfSites d L} (h : 2 < S.card) : plus S = 0 := by
  simp [plus,(zero_large h).2]

lemma minus_large {S : SetOfSites d L} (h : 2 < S.card) : minus S = 0 := by
  simp [minus,plus_large h]

/-- The two bonds in a nonzero commutator have a common site. -/
theorem second_large (U : ℝ) {S : SetOfSites d L} (h : 3 < S.card) :
    second d L U S = 0 := by
  have hz : bracket plus minus S = 0 := by
    refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun F _ => ?_
    split
    · rename_i hf
      have hi := Finset.card_pos.mpr hf.2
      have ht := Finset.card_union_add_card_inter T F
      rw [hf.1] at ht
      rcases (show 2 < T.card ∨ 2 < F.card by omega) with h1|h1
      · simp [plus_large h1]
      · simp [minus_large h1]
    · rfl
  rw [second,Pi.add_apply,Pi.smul_apply,hz,(zero_large (by omega : 2 < S.card)).1,
    smul_zero,add_zero]

def cutRotation (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (A : Family d L) (r : ℕ) :
    Rotation d L := ⟨Y,total (keep r A)⟩

lemma Dressed.keep_moment (hd : Dressed Y A B U c C κ n) (hk : 0 < κ)
    (hu : 1 ≤ κ*U^2) (hC : 0 ≤ C) (r : ℕ) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then (S.card:ℝ) * onorm (d := d) (keep r A S)
      else 0) ≤ 4 * C := by
  let E := A - second d L U
  have hU : 0 < U^2 := pos_of_mul_pos_right (zero_lt_one.trans_le hu) hk.le
  have hterm (S : SetOfSites d L) :
      (S.card:ℝ) * onorm (d := d) (keep r A S) ≤
        3 * (Real.exp (κ*S.card) * onorm (d := d) (A S)) +
        κ⁻¹ * (Real.exp (κ*S.card) * onorm (d := d) (E S)) := by
    have := onorm_nonneg (A S)
    have := onorm_nonneg (E S)
    unfold keep
    split
    · by_cases hs : S.card ≤ 3
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((show (S.card:ℝ) ≤ 3 by exact_mod_cast hs).trans
          (le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity)))) (onorm_nonneg _)
      · have he : E S = A S := by simp [E,second_large U (not_le.mp hs)]
        rw [he]
        apply le_add_of_nonneg_of_le (by positivity)
        rw [← mul_assoc κ⁻¹,inv_mul_eq_div]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀' hk).mpr
          (by linarith only [Real.add_one_le_exp (κ * S.card)])) (onorm_nonneg _)
    · simp only [onorm,map_zero,norm_zero,mul_zero]
      positivity
  have h1 := weight_at hd.bounded x
  have h2 := weight_at hd.correction x
  have h3 : κ⁻¹ * (C/U^2) ≤ C := by
    rw [inv_mul_eq_div,div_le_iff₀ hk,div_le_iff₀ hU]
    linarith only [mul_le_mul_of_nonneg_left hu hC]
  refine le_trans ?_ (show 3*C + κ⁻¹ * (C/U^2) ≤ 4*C by linarith)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by positivity)))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hx : x ∈ S
  · simpa only [ite_eq_left hx] using hterm S
  · simp [hx]

theorem Dressed.local_cut (hd : Dressed Y A B U c C κ n) (hk : 0 < κ)
    (hu : 1 ≤ κ*U^2) (hC : 0 ≤ C) (r : ℕ) :
    LocalDecomposition (cutRotation Y A r).W (keep r A) (8*C) where
  total_eq := rfl
  symm S := by
    unfold keep
    split
    · exact hd.terms.2.2.1 S
    · exact LinearMap.IsSymmetric.zero
  outside S := by
    unfold keep
    split
    · exact (hd.terms.1 S).2.1
    · exact OutsideCommute.zero S
  electrons S := by
    unfold keep
    split
    · exact (hd.terms.1 S).2.2
    · exact Commute.zero_left _
  doublons S := by
    unfold keep
    split
    · exact hd.diagonal S
    · exact Commute.zero_left _
  moment x := (hd.keep_moment hk hu hC r x).trans_eq (by ring)

end BeforeCut

end FixedU
