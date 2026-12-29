-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Conserving
public import FixedU.ExchangeTerms
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
namespace Remove
variable {d : Dim} {L : ℕ} [NeZero L]

lemma outside_spin {S : SetOfSites d L} {x : V d L} (hx : x ∈ S) (a : Fin 3) :
    OutsideCommute S (spinOp a x) := by
  unfold spinOp
  refine outsideCommute_sum _ _ _ fun σ _ => outsideCommute_sum _ _ _ fun τ _ => ?_
  exact (OutsideCommute.generator (a := (x,σ)) (b := (x,τ)) hx hx).smul _

lemma outside_single {S : SetOfSites d L} {x : V d L} (hx : x ∈ S) :
    OutsideCommute S (singleOp x) := by
  have h : OutsideCommute S (siteNumber x) :=
    outsideCommute_sum _ _ _ fun σ _ =>
      OutsideCommute.generator (a := (x,σ)) (b := (x,σ)) hx hx
  rw [singleOp,show (2:Op d L) = 1 + 1 by norm_num]
  exact h.mul (((OutsideCommute.one _).add (OutsideCommute.one _)).sub h)

lemma outside_pair (x y : V d L) : OutsideCommute {x,y} (singletOp x y) := by
  have hx : x ∈ ({x,y} : SetOfSites d L) := by simp
  have hy : y ∈ ({x,y} : SetOfSites d L) := by simp
  unfold singletOp
  exact (((outside_single hx).mul (outside_single hy)).smul _).sub
    (outsideCommute_sum _ _ _ fun a _ => (outside_spin hx a).mul (outside_spin hy a))

lemma outside_empty (x : V d L) : OutsideCommute {x} (emptyOp x) := by
  have h (σ : Fin 2) : OutsideCommute {x}
      (1 - create (x,σ) * annihilate (x,σ)) :=
    (OutsideCommute.one _).sub (OutsideCommute.generator (by simp) (by simp))
  exact (h 0).mul (h 1)

lemma outside_double (x : V d L) : OutsideCommute {x} (doubleOp x) := by
  have h (σ : Fin 2) : OutsideCommute {x} (create (x,σ) * annihilate (x,σ)) :=
    OutsideCommute.generator (by simp) (by simp)
  exact (h 0).mul (h 1)

lemma vacancy_change (x y : V d L) (ψ : Vec d L) :
    changeAt (d := d) x ψ (emptyOp y) = 0 := by
  by_cases h : x = y
  · subst y; exact empty_change x ψ
  · exact change_outside x ψ (outside_empty y) (by simpa using h)

lemma occupation_change (x y : V d L) (ψ : Vec d L) :
    changeAt (d := d) x ψ (doubleOp y) =
      if y = x then -expect (doubleOp x) ψ else 0 := by
  split
  · subst y; exact double_change x ψ
  · rename_i h
    exact change_outside x ψ (outside_double y) (by simpa using Ne.symm h)

def offDiagonal (U : ℝ) (x y : V d L) : Op d L :=
  bondHopD (d := d) x y - (exchangeJ U : ℂ) • singletOp x y

lemma off_norm {U : ℝ} (hu : 4 ≤ U) (x y : V d L) :
    onorm (d := d) (offDiagonal (d := d) U x y) ≤ 17 := by
  have hp : 0 < U := by linarith
  have hj : exchangeJ U ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by norm_num) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro ψ
  change ‖offDiagonal (d := d) U x y ψ‖ ≤ _
  rw [offDiagonal,LinearMap.sub_apply,LinearMap.smul_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hj.1]
  have h₁ : ‖bondHopD (d := d) x y ψ‖ ≤ 4 * ‖ψ‖ :=
    ((LinearMap.toContinuousLinearMap (bondHopD (d := d) x y)).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right (onorm_bondHopD_le x y) (norm_nonneg _))
  have h₂ := (mul_le_of_le_one_left (norm_nonneg _) hj.2).trans (Spin.singlet_norm x y ψ)
  linarith only [h₁,h₂]

def Peak (x : V d L) (ψ : Vec d L) : Prop :=
  ∀ y : V d L, expect (doubleOp y) ψ ≤ expect (doubleOp x) ψ

lemma peak_sum {x : V d L} {ψ : Vec d L} (hp : Peak (d := d) x ψ) (S : SetOfSites d L) :
    (∑ z ∈ S, expect (doubleOp z) ψ) ≤ (S.card:ℝ) * expect (doubleOp x) ψ := by
  simpa using Finset.sum_le_sum (s := S) (fun y _ => hp y)

lemma edge_change {U : ℝ} (hu : 4 ≤ U) {x : V d L} {ψ : Vec d L}
    (hp : Peak (d := d) x ψ) (y z : V d L) :
    changeAt (d := d) x ψ (bondEnergy (d := d) U y z) ≤
      if x ∈ ({y,z} : SetOfSites d L) then 136 * expect (doubleOp x) ψ else 0 := by
  have heq : changeAt (d := d) x ψ (bondEnergy (d := d) U y z) =
      changeAt (d := d) x ψ (offDiagonal (d := d) U y z) := by
    rw [bondEnergy,change_sub,change_add,change_add,vacancy_change,vacancy_change,
      add_zero,add_zero,offDiagonal,change_sub]
  rw [heq]
  split
  · rename_i hx
    have hc : Commute (offDiagonal (d := d) U y z)
        (localDoublonProj (d := d) {y,z} 0) := by
      apply Commute.sub_left
      · exact (commute_localDoublons_iff _ _).mp (commute_localDoublons_bondHopD y z) 0
      · exact (fixed_projector y z _).smul_left _
    apply (conserving_bound _ _ hc hx ψ).trans
    have hcard : (({y,z} : SetOfSites d L).card : ℝ) ≤ 2 := by
      by_cases h : y = z <;> simp [h]
    have hsum := (peak_sum hp {y,z}).trans
      (mul_le_mul_of_nonneg_right hcard (doubleOp_expect_nonneg x ψ))
    have ha := off_norm hu y z
    have hb := onorm_nonneg (offDiagonal (d := d) U y z)
    have hh := mul_le_mul_of_nonneg_left hsum hb
    have ht := mul_le_mul_of_nonneg_right ha (doubleOp_expect_nonneg x ψ)
    linarith only [hh,ht]
  · rename_i hx
    exact (change_outside x ψ ((outsideCommute_bondHopD y z).sub
      ((outside_pair y z).smul _)) hx).le

end Remove

end ExactHubbard
