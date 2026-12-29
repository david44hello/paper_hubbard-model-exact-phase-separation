-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Spin
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
open scoped InnerProductSpace ComplexConjugate
variable {d : Dim} {L : ℕ} [NeZero L]

def variation (ψ : Vec d L) (β : Occupation d L → ℝ) (A : Op d L) : ℝ :=
  expect A (weighted (d := d) (Real.cos ∘ β) ψ) +
  expect A (weighted (d := d) (Real.sin ∘ β) ψ) - expect A ψ

variable (ψ : Vec d L) (β : Occupation d L → ℝ)

@[simp] lemma var_zero : variation (d := d) ψ β 0 = 0 := by
  simp [variation,expect]

lemma var_add (A B : Op d L) : variation (d := d) ψ β (A+B) =
    variation (d := d) ψ β A + variation (d := d) ψ β B := by
  simp only [variation,Spin.expect_add (d := d)]
  ring

lemma var_sub (A B : Op d L) : variation (d := d) ψ β (A-B) =
    variation (d := d) ψ β A - variation (d := d) ψ β B := by
  simp only [variation,expect,LinearMap.sub_apply,inner_sub_right,Complex.sub_re]
  ring

lemma var_scale (a : ℝ) (A : Op d L) :
    variation (d := d) ψ β ((a:ℂ) • A) = a * variation (d := d) ψ β A := by
  simp only [variation,expect,LinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
  ring

lemma var_sum {ι : Type} (B : Finset ι) (A : ι → Op d L) :
    variation (d := d) ψ β (∑ i ∈ B, A i) = ∑ i ∈ B, variation (d := d) ψ β (A i) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, var_add, ih]

lemma split_mass :
    ‖weighted (d := d) (Real.cos ∘ β) ψ‖^2 +
    ‖weighted (d := d) (Real.sin ∘ β) ψ‖^2 = ‖ψ‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  simp only [weighted,WithLp.ofLp_toLp,Function.comp_apply,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs,← add_mul,Real.cos_sq_add_sin_sq,one_mul]

lemma var_commute (A : Op d L)
    (hc : Commute A (maskOp (d := d) (Real.cos ∘ β)))
    (hs : Commute A (maskOp (d := d) (Real.sin ∘ β))) :
    variation (d := d) ψ β A = 0 := by
  have he (θ : Occupation d L → ℝ) (h : Commute A (maskOp (d := d) θ)) :
      A (weighted (d := d) θ ψ) = weighted (d := d) θ (A ψ) :=
    LinearMap.congr_fun h.eq ψ
  rw [variation, sub_eq_zero]
  simp only [expect,he _ hc,he _ hs,PiLp.inner_apply,Complex.re_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X _
  have hw (θ : Occupation d L → ℝ) :
      (⟪weighted (d := d) θ ψ X, weighted (d := d) θ (A ψ) X⟫_ℂ).re =
        (θ X)^2 * (⟪ψ X, A ψ X⟫_ℂ).re := by
    change (⟪(θ X:ℂ) • ψ X, (θ X:ℂ) • A ψ X⟫_ℂ).re = _
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,sq,mul_assoc]
  rw [hw,hw,← add_mul]
  simp [Function.comp_apply,Real.cos_sq_add_sin_sq]

omit [NeZero L] in
lemma composed {β : Occupation d L → ℝ} (hn : numberOnly (d := d) β) (f : ℝ → ℝ) :
    numberOnly (d := d) (f ∘ β) := fun _ _ h => congrArg f (hn _ _ h)

lemma charge_split (hn : numberOnly (d := d) β) (A : SetOfSites d L) :
    variation (d := d) ψ β (chargeOp (d := d) A) = 0 := by
  have comm (θ : Occupation d L → ℝ) (h : numberOnly (d := d) θ) :
      Commute (chargeOp (d := d) A) (maskOp (d := d) θ) :=
    (Commute.sum_left _ _ _ fun x _ => empty_commutes h x).sub_left
      (Commute.sum_left _ _ _ fun x _ => double_commutes h x)
  exact var_commute ψ β _ (comm _ (composed hn _)) (comm _ (composed hn _))

lemma doubles_split (hn : numberOnly (d := d) β) (A : SetOfSites d L) :
    variation (d := d) ψ β (localDoublons (d := d) A) = 0 := by
  apply var_commute
  · exact Commute.sum_left _ _ _ fun x _ => double_commutes (composed hn _) x
  · exact Commute.sum_left _ _ _ fun x _ => double_commutes (composed hn _) x

lemma bond_variation (hn : numberOnly (d := d) β) (U : ℝ) (x y : V d L) (h : x ≠ y) :
    variation (d := d) ψ β (bondEnergy (d := d) U x y) ≤
      (∑ X, ‖ψ X‖^2 * moveCost (d := d) x y β X) / 2 := by
  have he (a : V d L) : variation (d := d) ψ β (emptyOp a) = 0 :=
    var_commute ψ β _ (empty_commutes (composed hn _) a) (empty_commutes (composed hn _) a)
  have hs : variation (d := d) ψ β (singletOp x y) = 0 :=
    var_commute ψ β _ (singlet_commutes (composed hn _) x y)
      (singlet_commutes (composed hn _) x y)
  rw [bondEnergy,var_sub,var_add,var_add,var_scale,he,he,hs,mul_zero,sub_zero,add_zero,add_zero]
  exact sub_le_iff_le_add'.mpr (bond_split h ψ β)

end ExactHubbard
