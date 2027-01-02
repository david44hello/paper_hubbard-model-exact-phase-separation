-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FiniteRecipe
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open Finset
variable {d : Dim} {L r : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

def siteMass (A : Family d L) (x : V d L) :=
  ∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (A S) else 0

lemma site_add (A B : Family d L) (x : V d L) :
    siteMass (A+B) x ≤ siteMass A x + siteMass B x := by
  rw [siteMass,siteMass,siteMass,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  split
  · exact onorm_add_le _ _
  · simp

lemma onsite_mass (hu : 0 < U) (x : V d L) :
    siteMass (onsite d L U) x ≤ U := by
  have hz (S : SetOfSites d L) (hs : S ≠ {x}) (hx : x ∈ S) :
      onsite d L U S = 0 := by
    refine sum_eq_zero fun y _ => ite_eq_right ?_
    rintro rfl
    simp only [mem_singleton] at hx
    exact hs (by rw [hx])
  rw [siteMass,sum_eq_single {x}]
  · simp only [mem_singleton,ite_true,onsite,singleton_inj,sum_ite_eq',mem_univ]
    have hd : onorm (d := d) (doubleOp x) ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun ψ => by rw [one_mul]; exact norm_doubleOp_le x ψ)
    unfold onorm at *
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]
    exact mul_le_of_le_one_right hu.le hd
  · intro S _ hs
    split
    · rename_i hx; simp [hz S hs hx,onorm]
    · rfl
  · simp

lemma core_bound (hj : 0 < exchangeJ U) (S : SetOfSites d L) :
    onorm (d := d) (Pair.core d L U S) ≤ 8 + 26*exchangeJ U := by
  by_cases h : 2 < S.card
  · rw [Pair.core_zero h]
    simp only [onorm,map_zero,norm_zero]
    positivity
  have hs : (S.card:ℝ) ≤ 2 := by exact_mod_cast le_of_not_gt h
  have hb : onorm (d := d) (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S then
        bondHopD x y else 0) ≤ 16 := by
    refine (sum_bound _ _ (C := (S.card:ℝ)*4) fun x _ => sum_bound _ _ fun y _ => ?_).trans ?_
    · split
      · exact onorm_bondHopD_le _ _
      · norm_num [onorm]
    · nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hsi : onorm (d := d) (singletTerm S) ≤ 52 := by
    unfold singletTerm
    refine (sum_bound _ _ (C := (S.card:ℝ)*13) fun x _ => sum_bound _ _ fun y _ => ?_).trans ?_
    · split
      · exact Pair.singlet_size _ _
      · norm_num [onorm]
    · nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  rw [Pair.core,Pi.sub_apply,Pi.smul_apply,vZeroTerm]
  unfold onorm at *
  rw [map_sub,map_smul,map_smul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : 0 < (1/2:ℝ)),abs_of_pos (half_pos hj)]
  linarith only [hb,mul_le_mul_of_nonneg_left hsi hj.le]

lemma core_mass (hj : 0 < exchangeJ U) (hl : 3 ≤ L) (x : V d L) :
    siteMass (Pair.core d L U) x ≤ shortFactor d (8+26*exchangeJ U) := by
  let B := twoStep (torusGraph d.toNat L) x
  have hB := two_step_card (torusGraph d.toNat L) (torus_degree_cap d L) x
  let C := 8+26*exchangeJ U
  have hc : 0 ≤ C := by unfold C; positivity
  calc
    _ ≤ ∑ S : SetOfSites d L, if S ∈ B.powerset then C else 0 := by
      refine sum_le_sum fun S _ => ?_
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]
        split
        · exact core_bound hj S
        · rename_i hf
          have hz : Pair.core d L U S = 0 := by
            by_contra hne
            have hs : S.card ≤ 2 := le_of_not_gt fun h => hne (Pair.core_zero h)
            have hg := support_of_agrees (Pair.core_shapes d U)
              (Pair.core_agrees U (by omega : 2 < L)) (by omega : S.card < L) hne
            exact hf (mem_powerset.mpr (connected_small _ (by omega) hg hx))
          simp [hz,onorm]
      · rw [ite_eq_right hx]; split <;> [exact hc; exact le_rfl]
    _ = (2:ℝ)^B.card * C := by
      have eq : univ.filter (fun S : SetOfSites d L => S ∈ B.powerset) = B.powerset := by
        ext S; simp only [mem_filter,mem_univ,true_and]
      rw [← sum_filter,eq,sum_const,card_powerset,nsmul_eq_mul]
      push_cast
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hB) hc

def budget (d : Dim) (U C₀ ε : ℝ) :=
  U + shortFactor d (8+26*exchangeJ U) + (shortFactor d C₀ * exchangeJ U + ε * exchangeJ U)

lemma budget_pos (d : Dim) (hu : 0 < U) (hc : 0 < C₀) (he : 0 ≤ ε) :
    0 < budget d U C₀ ε := by unfold budget shortFactor exchangeJ; positivity

lemma mass_bound (hu : 0 < U) (hc : 0 < C₀) (hl : 3 ≤ L)
    (hA : Z.BoundsAt U C₀ ε L) (x : V d L) :
    siteMass (pieces Z U L) x ≤ budget d U C₀ ε := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  exact (site_add _ _ x).trans (add_le_add
    ((site_add _ _ x).trans (add_le_add (onsite_mass hu x) (core_mass hj hl x)))
    ((site_add _ _ x).trans (add_le_add (Remove.short_moment hA hj hc.le x)
      (Remove.long_moment hA x))))

end ExactHubbard.Full
