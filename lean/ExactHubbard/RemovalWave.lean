-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemovalRecursion
public import WeakExchange.EdgeRemovals
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

variable {W : Type} [Fintype W] [DecidableEq W] {x : W} {S D : Finset W}
    (θ : W → ℝ) (ζ η : TJConf W) (M : Entries W)
    {κ : Type} [Fintype κ] (F : TJConf W → EuclideanSpace ℂ κ)

lemma kept_all (hz : ∀ x ∉ S, θ x = 0) :
    keptWeight θ S ζ = ∏ y ∈ holes ζ, Real.cos (θ y) := by
  have he : ∏ y ∈ S, retainFactor y (θ y) ζ = ∏ y, retainFactor y (θ y) ζ :=
    Finset.prod_subset (Finset.subset_univ _) fun y _ hy => by simp [retainFactor,hz y hy]
  rw [keptWeight,he,holes,Finset.prod_filter]
  rfl

lemma coeff_remove (hz : ∀ x ∉ S, θ x = 0) (D : Finset W) :
    removeHoles (stdSign W) 0 θ F ζ D =
      (cutCoeff θ S D ζ : ℂ) • F (unfillHoles D ζ) := by
  simp only [removeHoles,WithLp.ofLp_toLp,cutCoeff,kept_all θ ζ hz,remWeight]
  split
  · ext i
    simp only [PiLp.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]
    ring
  simp

theorem cut_wave (hz : ∀ x ∉ S, θ x = 0) :
    let G := removeHolesEuclidean (stdSign W) 0 θ F
    ⟪G ζ,G η⟫_ℂ = cutDensity θ S (fun a b => ⟪F a,F b⟫_ℂ) ζ η := by
  intro G
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  have he (D : Finset W) :
      (∑ i, ⟪G ζ (D,i),G η (D,i)⟫_ℂ) =
        ⟪removeHoles (stdSign W) 0 θ F ζ D,removeHoles (stdSign W) 0 θ F η D⟫_ℂ := by
    rw [PiLp.inner_apply]
    rfl
  simp_rw [he]
  have hs (D : Finset W) (_ : D ∈ Finset.univ) (hd : D ∉ S.powerset) :
      ⟪removeHoles (stdSign W) 0 θ F ζ D,removeHoles (stdSign W) 0 θ F η D⟫_ℂ = 0 := by
    rw [removeHoles_apply_eq_zero_of_not_subset (U := S)
      (fun z h => by rw [hz z h,Real.sin_zero]) F ζ (mt Finset.mem_powerset.mpr hd),
      inner_zero_left]
  rw [← Finset.sum_subset (Finset.subset_univ S.powerset) hs]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [coeff_remove θ ζ F hz,coeff_remove θ η F hz,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,kernelTerm,mul_assoc]

end ExactHubbard.Coherent
