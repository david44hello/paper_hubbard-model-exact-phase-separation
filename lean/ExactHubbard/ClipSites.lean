-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ClipLink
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

open Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {A S : Region d L} {U R C₀ μ ε a₀ : ℝ}
    {Z : Interaction d} {f : Ensemble d L} {κ : Type} [Fintype κ]
    {F : TJConf (V d L) → EuclideanSpace ℂ κ}

def clipRate (d : Dim) (C₀ : ℝ) := shortFactor d C₀ + 4 * (d.toNat:ℝ) * 35000

lemma clip_site (hu : 300000 ≤ U) (hc : 0 ≤ C₀) (hm : 0 ≤ μ) (a₀ : ℝ)
    (A S : Region d L) (f : Ensemble d L) (k : V d L → ℝ)
    (x : V d L) (hk : k x ≤ U/4) :
    let R := polaronR d U
    let Y := clip R S A f
    let m := reducedSlope d U μ C₀
    atom Y U a₀ μ k x + m * Y.avg (emptyOp x) + 4 * (d.toNat:ℝ) * bondDebit R S A f x ≤
      atom f U a₀ μ k x + m * f.avg (emptyOp x) +
      if x ∈ lostSites d R S A then clipRate d C₀ / R^d.toNat else 0 := by
  intro R Y m
  let θ := thetaS d R S A
  have hr := polaronR_pos d (by linarith only [hu] : 0 < U)
  have hD : Y.avg (doubleOp x) = (1-Real.sin (θ x)^2)*f.avg (doubleOp x) := by
    unfold Y
    rw [clip,run_double _ _ _ _ (Finset.nodup_toList _),
      clip_factor,sine_loss]
  have hE : Y.avg (emptyOp x) = (1-Real.sin (θ x)^2)*f.avg (emptyOp x) := by
    unfold Y
    rw [clip,run_empty _ _ _ _ (Finset.nodup_toList _),clip_factor,sine_loss]
  have hd : 4 * (d.toNat:ℝ) * 17476 ≤ U - 2*d.toReal - k x := by
    have ha : (d.toNat:ℝ) ≤ 3 := by cases d <;> norm_num [Dim.toNat]
    have hb : d.toReal ≤ 3 := by cases d <;> norm_num [Dim.toReal]
    linarith only [ha,hb,hu,hk]
  have hw := mul_le_mul_of_nonneg_right hd
    (mul_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg (Real.sin (θ x)))) (avg_double f x))
  have hz := mul_nonneg hm (mul_nonneg (sq_nonneg (Real.sin (θ x))) (avg_double f x))
  have hs : Real.sin (θ x)^2 * f.avg (emptyOp x) ≤ 1 :=
    (mul_le_of_le_one_left (avg_empty _ _)
      (by nlinarith [Real.sin_sq_add_cos_sq (θ x),sq_nonneg (Real.cos (θ x))])).trans
        (empty_cap f x)
  have hl := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ shortFactor d C₀ / R^d.toNat by unfold R shortFactor; positivity)
  rw [atom,atom,hD,hE,bondDebit,savedD]
  by_cases hj : x ∈ lostSites d R S A
  · rw [ite_eq_left hj,ite_eq_left hj]
    unfold m reducedSlope clipRate
    unfold θ R at *
    simp only [div_eq_mul_inv] at hl ⊢
    linarith only [hl,hw,hz]
  have ht : θ x = 0 := thetaS_eq_zero_of_notMem_lostSites d R S A hj
  unfold θ at ht
  simp only [ite_eq_right hj,θ,ht,Real.sin_zero]
  ring_nf
  exact le_rfl

theorem clip_sites (hu : 300000 ≤ U) (hc : 0 ≤ C₀) (hm : 0 ≤ μ) (a₀ : ℝ)
    (A S : Region d L) (f : Ensemble d L) (k : V d L → ℝ) (hk : ∀ x, k x ≤ U/4) :
    let R := polaronR d U
    let Y := clip R S A f
    let m := reducedSlope d U μ C₀
    (∑ x ∈ A, atom Y U a₀ μ k x) + m * Y.avg (localVacancies A) +
        4 * (d.toNat:ℝ) * (∑ x ∈ A, bondDebit R S A f x) ≤
      (∑ x ∈ A, atom f U a₀ μ k x) + m * f.avg (localVacancies A) +
        clipRate d C₀ * regionVol (d := d) U (lostSites d R S A) := by
  intro R Y m
  have h := Finset.sum_le_sum (s := A) fun x _ => clip_site hu hc hm a₀ A S f k x (hk x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (show lostSites d (polaronR d U) S A ⊆ A from
      Finset.filter_subset _ _),Finset.sum_const,nsmul_eq_mul] at h
  rw [localVacancies,avg_sum,avg_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply h.trans_eq
  unfold regionVol R
  ring

end ExactHubbard.Coherent
