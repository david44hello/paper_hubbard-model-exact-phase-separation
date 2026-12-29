-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SurfaceRegister
public import WeakExchange.JointKinIntegral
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
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L} {Ω κ κ' : Type} [MeasurableSpace Ω] [Fintype κ] [Fintype κ']
    {ν : Measure Ω} {F : Ω → TJConf (V d L) → EuclideanSpace ℂ κ}
    {Ξ : TJConf (V d L) → EuclideanSpace ℂ κ'} (h : Resolves ν F Ξ)
include h

lemma norm_integrable (x : TJConf (V d L)) :
    Integrable (fun ω => ‖F ω x‖^2) ν := by
  simpa only [real_inner_self_eq_norm_sq] using integrable_inner_real_of_complex h.2.2.2.2.1 x x

lemma norm_integral : nsq Ξ = ∫ ω, nsq (F ω) ∂ν := by
  unfold nsq
  rw [integral_finsetSum _ (fun x _ => norm_integrable h x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← real_inner_self_eq_norm_sq,euclid_inner_real_eq_re,h.2.2.2.2.2]
  refine (integral_re (h.2.2.2.2.1 x x)).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ fun ω =>
    (euclid_inner_real_eq_re (F ω x) (F ω x)).symm.trans (real_inner_self_eq_norm_sq _))

lemma singlets_integrable (I : Region d L) : Integrable (fun ω => singlets d I (F ω)) ν := by
  unfold singlets qf
  refine Integrable.div_const (integrable_finsetSum _ fun e _ =>
    integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => ?_) _
  exact (integrable_inner_real_of_complex h.2.2.2.2.1 x y).const_mul _

theorem surface_integral (I : Region d L) (R m : ℝ) :
    Integrable (fun ω => surfaceEnergy d R m I (F ω)) ν ∧
    surfaceEnergy d R m I Ξ = ∫ ω, surfaceEnergy d R m I (F ω) ∂ν := by
  let c := exchangeDensity d.toNat / d.toReal * ((bonds d L I).card / (2:ℝ))
  have hk := (h.integrable_kinetic I).const_mul (R^2)
  have ho : Integrable (fun ω => occupation d I (F ω)) ν :=
    integrable_finsetSum _ fun x _ => (norm_integrable h x).const_mul _
  have hm := ho.const_mul m
  have hn : Integrable (fun ω => nsq (F ω)) ν :=
    integrable_finsetSum _ fun x _ => norm_integrable h x
  have hc := hn.const_mul c
  have hs := singlets_integrable h I
  have he : Integrable (fun ω => (c * nsq (F ω) - singlets d I (F ω)) / R^d.toNat) ν :=
    (hc.sub hs).div_const _
  have hkm : Integrable (fun ω => R^2 * kinetic d I (F ω) - m * occupation d I (F ω)) ν :=
    hk.sub hm
  refine ⟨(hk.sub hm).add he,?_⟩
  unfold surfaceEnergy
  rw [integral_add hkm he,integral_sub hk hm,integral_div,integral_sub hc hs,
    integral_const_mul,integral_const_mul,integral_const_mul,h.1,h.2.1,h.2.2.1,norm_integral h]

theorem increment_integral (A B : Region d L) (R m : ℝ) :
    Integrable (fun ω => increment d A B R m (F ω)) ν ∧
    increment d A B R m Ξ = ∫ ω, increment d A B R m (F ω) ∂ν := by
  obtain ⟨hi,he⟩ := surface_integral h Finset.univ R m
  obtain ⟨ha,ha'⟩ := surface_integral h A R m
  obtain ⟨hb,hb'⟩ := surface_integral h B R m
  refine ⟨(hi.sub ha).sub hb,?_⟩
  unfold increment
  have hx : Integrable (fun ω => surfaceEnergy d R m Finset.univ (F ω) -
      surfaceEnergy d R m A (F ω)) ν := hi.sub ha
  rw [integral_sub hx hb,integral_sub hi ha,he,ha',hb']

end ExactHubbard.Coherent
