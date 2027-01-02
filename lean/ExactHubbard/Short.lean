-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Matched
public import ExactHubbard.LocalProjection
public import ExactHubbard.Conserving
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
namespace Pair
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L}

def short (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Family d L := second d L U - core d L U

lemma eq_short (U : ℝ) (S : SetOfSites d L) :
    short d L U S = ((U⁻¹:ℝ):ℂ) • bracket plus minus S +
      ((exchangeJ U/2:ℝ):ℂ) • singletTerm S := by
  simp only [short,second,core,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  abel

lemma all_projectors (x y : V d L) (S : SetOfSites d L) (k : ℕ) :
    Commute (singletOp x y) (localDoublonProj (d := d) S k) := by
  let β := fun X : Occupation d L =>
    if (S ∩ FixedU.doublons (d := d) X).card = k then (1:ℝ) else 0
  have hn : numberOnly (d := d) β := by
    intro X Y h
    have hn (T : Occupation d L) (a : V d L) :
        a ∈ FixedU.doublons (d := d) T ↔ occupancy (d := d) T a = 2 := by
      rw [occupancy_pair]
      by_cases h₁ : (a,0) ∈ T <;> by_cases h₂ : (a,1) ∈ T <;> simp [FixedU.doublons,h₁,h₂]
    have he : FixedU.doublons (d := d) X = FixedU.doublons (d := d) Y := by
      ext a; rw [hn,hn,h a]
    simp [β,he]
  have hp : localDoublonProj (d := d) S k = maskOp (d := d) β := by
    ext ψ X
    rw [localDoublonProj_apply]
    change _ = (β X:ℂ)*ψ X
    unfold β
    split <;> simp
  rw [hp]
  exact singlet_commutes hn x y

theorem short_commutes (U : ℝ) (S : SetOfSites d L) :
    Commute (short d L U S) (localDoublons S) := by
  have hb : Commute (bracket plus minus S) (localDoublons S) := by
    rw [← exchange_diag]
    exact commute_localDoublons_pinchDoublons _ _
  rw [eq_short]
  refine (hb.smul_left _).add_left (Commute.smul_left ?_ _)
  rw [commute_localDoublons_iff]
  intro k
  unfold singletTerm
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
  split
  · exact all_projectors x y S k
  · exact Commute.zero_left _

lemma singlet_size (x y : V d L) : onorm (d := d) (singletOp x y) ≤ 13 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ψ => Spin.singlet_norm x y ψ

lemma short_size {U : ℝ} (hu : 0 < U) (S : SetOfSites d L) :
    onorm (d := d) (short d L U S) ≤ 8300 * exchangeJ U := by
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  by_cases hs : 3 < S.card
  · rw [short,Pi.sub_apply,second_zero hs,core_zero (by omega),sub_zero]
    simpa [onorm] using (show 0 ≤ 8300*exchangeJ U by positivity)
  have hcard : (S.card : ℝ) ≤ 3 := by exact_mod_cast le_of_not_gt hs
  have h₁ : onorm (d := d) (singletTerm S) ≤ 117 := by
    unfold singletTerm
    refine (sum_bound _ _ (C := (S.card:ℝ)*13) fun x _ =>
      sum_bound _ _ fun y _ => ?_).trans ?_
    · split
      · exact singlet_size x y
      · norm_num [onorm]
    · nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have h₂ : onorm (d := d) (bracket plus minus S) ≤ 32768 := by
    rw [bracket_local]
    refine (sum_bound _ _ (C := (S.powerset.card:ℝ)*512) fun T _ =>
      sum_bound _ _ fun F _ => ?_).trans ?_
    · split
      · exact comm_bound _ _
      · norm_num [onorm]
    · have h8 : (S.powerset.card:ℝ) ≤ 8 := by
        rw [Finset.card_powerset]
        exact_mod_cast (show 2^S.card ≤ (8:ℕ) from pow_le_pow_right₀ (by norm_num)
          (show S.card ≤ 3 from le_of_not_gt hs))
      nlinarith [Nat.cast_nonneg (α := ℝ) S.powerset.card]
  rw [eq_short]
  unfold onorm at *
  rw [map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hu),abs_of_pos (half_pos hj)]
  have h₃ := mul_le_mul_of_nonneg_left h₁ (half_pos hj).le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr hu).le
  unfold exchangeJ at *
  simp only [div_eq_mul_inv] at h₃ h₄ ⊢
  linarith only [h₃,h₄,inv_pos.mpr hu]

lemma uncut_short (U : ℝ) (hL : 3 < L) :
    keep (L-1) (short d L U) = short d L U := by
  funext S
  rw [keep]
  split
  · rfl
  · rw [short,Pi.sub_apply,second_zero (by omega),core_zero (by omega),sub_zero]

theorem short_properties {U : ℝ} (hu : 0 < U) (hL : 3 < L)
    {P : Series d} (hs : Shapes P) (ha : Agrees P (short d L U)) :
    restrict P L = short d L U ∧ GoodTerms (restrict P L) ∧
    ∀ S, (3 < S.card → restrict P L S = 0) ∧
      onorm (d := d) (restrict P L S) ≤ 8300 * exchangeJ U ∧
      Commute (restrict P L S) (localDoublons S) ∧
      ∀ ψ : Vec d L, localDoublons (d := d) S ψ = 0 →
        localVacancies (d := d) S ψ = 0 → restrict P L S ψ = 0 := by
  have h := restrict_good hs ha ((second_symm d L U).diff (core_symm d L U))
  have heq := (restrict_agrees ha).trans (uncut_short U hL)
  refine ⟨heq,h,?_⟩
  rw [heq] at h ⊢
  intro S
  refine ⟨fun h₃ => ?_,short_size hu S,short_commutes U S,fun _ => short_zero U (h.1 S).2.1⟩
  rw [short,Pi.sub_apply,second_zero h₃,core_zero (by omega),sub_zero]

end Pair

end ExactHubbard
