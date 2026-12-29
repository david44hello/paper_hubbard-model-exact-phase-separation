-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PartialMean
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {x y : V d L} {A S : SetOfSites d L} {W : Op d L}

lemma double_le (A : SetOfSites d L) (ψ : Vec d L) (x : V d L) :
    mean (d := d) A ψ (doubleOp x) ≤ expect (doubleOp x) ψ := by
  by_cases hx : x ∈ A
  · rw [doubles ψ hx]
    exact doubleOp_expect_nonneg _ _
  exact (mean_outside ψ (Remove.outside_double x) (by simpa using hx)).le

lemma insert_cost (hx : x ∉ A) (hxs : x ∈ S)
    (hc : Commute W (localDoublonProj (d := d) S 0)) (ψ : Vec d L) :
    mean (d := d) (insert x A) ψ W ≤ mean (d := d) A ψ W +
      4 * onorm (d := d) W * ∑ y ∈ S, expect (doubleOp y) ψ := by
  rw [mean_insert hx]
  refine add_le_add_right ?_ _
  have h := Finset.sum_le_sum (s := A.powerset) fun D _ =>
    Remove.conserving_bound S W hc hxs (erase (d := d) A D ψ)
  rw [← Finset.mul_sum,Finset.sum_comm (t := S)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => double_le A ψ y)
    (mul_nonneg (by norm_num) (onorm_nonneg _)))

lemma inside_cost (hc : Commute W (localDoublonProj (d := d) S 0)) (ψ : Vec d L)
    (A : SetOfSites d L) (hA : A ⊆ S) :
    mean (d := d) A ψ W ≤ expect W ψ +
      A.card * (4 * onorm (d := d) W * ∑ y ∈ S, expect (doubleOp y) ψ) := by
  induction A using Finset.induction_on with
  | empty => simp [mean_empty]
  | @insert x A hx ih =>
    have h := Finset.insert_subset_iff.mp hA
    rw [Finset.card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith only [insert_cost hx h.1 hc ψ,ih h.2]

theorem recorded_cost (ho : OutsideCommute S W)
    (hc : Commute W (localDoublonProj (d := d) S 0)) (ψ : Vec d L) :
    ∑ D, expect W (Ensemble.eraseBranch (d := d) ψ D) ≤ expect W ψ +
      S.card * (4 * onorm (d := d) W * ∑ y ∈ S, expect (doubleOp y) ψ) := by
  rw [← mean_inside ψ ho (Finset.Subset.refl S)]
  exact inside_cost hc ψ S (Finset.Subset.refl _)

lemma bond_cost {U : ℝ} (hu : 4 ≤ U) (x y : V d L) (ψ : Vec d L) :
    ∑ D, expect (bondEnergy U x y) (Ensemble.eraseBranch (d := d) ψ D) ≤
      expect (bondEnergy U x y) ψ + 136 * (expect (doubleOp x) ψ + expect (doubleOp y) ψ) := by
  let T : SetOfSites d L := {x,y}
  let A : Op d L := bondHopD (d := d) x y - (exchangeJ U:ℂ) • singletOp x y
  have ho : OutsideCommute T A :=
    (outsideCommute_bondHopD x y).sub ((Remove.outside_pair x y).smul _)
  have hp : Commute A (localDoublonProj (d := d) T 0) :=
    ((commute_localDoublons_iff _ _).mp (commute_localDoublons_bondHopD x y) 0).sub_left
      ((Remove.fixed_projector x y T).smul_left _)
  have hn : onorm (d := d) A ≤ 17 := by
    have hj : 0 < exchangeJ U := by unfold exchangeJ; exact div_pos (by norm_num) (by linarith)
    have hj' : exchangeJ U ≤ 1 := (div_le_one (by linarith : 0 < U)).mpr hu
    have hh := onorm_bondHopD_le x y
    have hs := Pair.singlet_size x y
    unfold A
    unfold onorm at hh hs ⊢
    rw [map_sub,map_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hj]
    linarith only [hh,mul_le_of_le_one_left
      (norm_nonneg (LinearMap.toContinuousLinearMap (singletOp x y))) hj',hs]
  have hT : (T.card:ℝ) ≤ 2 := by exact_mod_cast (show T.card ≤ 2 from Finset.card_le_two)
  have hD : ∑ z ∈ T, expect (doubleOp z) ψ ≤ expect (doubleOp x) ψ + expect (doubleOp y) ψ := by
    by_cases he : x = y
    · subst y; simp [T,doubleOp_expect_nonneg]
    · simp [T,he]
  have hc := recorded_cost ho hp ψ
  have hb : T.card * (4 * onorm (d := d) A * ∑ z ∈ T, expect (doubleOp z) ψ) ≤
      136 * (expect (doubleOp x) ψ + expect (doubleOp y) ψ) := by
    have hpos := onorm_nonneg A
    have hs : 0 ≤ ∑ z ∈ T, expect (doubleOp z) ψ :=
      Finset.sum_nonneg fun _ _ => doubleOp_expect_nonneg _ _
    rw [show (136:ℝ) = 2*(4*17) by norm_num,mul_assoc 2 (4*17)]
    gcongr
  have hv (z : V d L) : ∑ D, expect (emptyOp z) (Ensemble.eraseBranch (d := d) ψ D) =
      expect (emptyOp z) ψ := by
    rw [← mean_inside ψ (Remove.outside_empty z) (Finset.Subset.refl _),vacancies]
  have heq (φ : Vec d L) : expect (bondEnergy U x y) φ =
      expect A φ + expect (emptyOp x) φ + expect (emptyOp y) φ := by
    simp only [bondEnergy,A,expect,LinearMap.add_apply,LinearMap.sub_apply,inner_add_right,
      inner_sub_right,Complex.add_re,Complex.sub_re]
    ring
  simp_rw [heq,Finset.sum_add_distrib,hv]
  linarith only [hc,hb]

end ExactHubbard.Restore
