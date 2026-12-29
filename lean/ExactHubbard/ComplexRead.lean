-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.JointLabelInner
public import ExactHubbard.Sign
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

open MeasureTheory
open HubbardDoping (holeVec)
open HubbardDoping.Body (ampl allMeasure)
open HubbardDoping.Spin (Label)
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (cell : α → ι) (f g : TJConf α → ℂ)

lemma exterior_linear (z : ℂ) (ω : ι → Label α) :
    exteriorAmp cell (z • f) ω = z • exteriorAmp cell f ω := by
  ext Y
  change ampl cell Y ω (holeVec (z • f) Y) = z * ampl cell Y ω (holeVec f Y)
  unfold ampl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [holeVec,Pi.smul_apply,smul_eq_mul]
  split <;> ring

/-- Exterior spin measurements preserve the imaginary as well as the
real part of each reduced entry, with independent interior indices. -/
theorem complex_read :
    Integrable (fun ω => ⟪exteriorAmp cell f ω,exteriorAmp cell g ω⟫_ℂ) (allMeasure α ι) ∧
    (∫ ω, ⟪exteriorAmp cell f ω,exteriorAmp cell g ω⟫_ℂ ∂allMeasure α ι) =
      ∑ η, ⟪f η,g η⟫_ℂ := by
  obtain ⟨hr,er⟩ := exteriorAmp_inner cell f g
  obtain ⟨hi,ei⟩ := exteriorAmp_inner cell (Complex.I • f) g
  simp only [exterior_linear,inner_smul_left,Complex.conj_I,neg_mul,Complex.neg_re,
    Complex.I_mul_re,neg_neg,Pi.smul_apply] at hi ei
  let u := fun ω => ⟪exteriorAmp cell f ω,exteriorAmp cell g ω⟫_ℂ
  have h : (fun ω => (u ω).re + Complex.I * (u ω).im) = u := by
    funext ω
    rw [mul_comm,Complex.re_add_im]
  change Integrable u _ ∧ (∫ ω, u ω ∂_) = _
  have h₁ : Integrable (fun ω => ((u ω).re:ℂ)) (allMeasure α ι) := hr.ofReal
  have h₂ : Integrable (fun ω => Complex.I * (u ω).im) (allMeasure α ι) :=
    hi.ofReal.const_mul _
  constructor
  · exact h ▸ (show Integrable (fun ω => (u ω).re + Complex.I * (u ω).im)
      (allMeasure α ι) from h₁.add h₂)
  · conv_lhs => rw [← h]
    rw [integral_add h₁ h₂,integral_const_mul,integral_complex_ofReal,integral_complex_ofReal]
    unfold u
    rw [er,ei,Complex.ofReal_sum,Complex.ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm,Complex.re_add_im]

end ExactHubbard.Coherent
