-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SuppliedRegions
public import ExactHubbard.NearBuffer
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

open GlueAverage Marginal Marginal.RefCells

lemma dense_monotone {d : Dim} {L : ℕ} [NeZero L] {c C : ℝ} (hc : c ≤ C)
    (f : Ensemble d L) (Z : Interaction d) (U a μ ε : ℝ) (v : V d L → ℝ)
    (π : Law (Region d L)) :
    π.mean (denseRhs f Z U a μ ε c v) ≤ π.mean (denseRhs f Z U a μ ε C v) := by
  apply π.mean_le
  intro I _
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
      (Layout.D_pos f (edgeLayer (d := d) I)))) le_rfl

lemma combine_surface {L q : ℕ} [NeZero L]
    (O : Region .d3 L) (E B e b : Sites .d3 L → ℝ)
    {R w a t u v x y z C₁ Cw e₀ b₀ : ℝ} (hr : 0 < R) (hw : 0 < w)
    (he : 0 ≤ e₀) (hb : 0 ≤ b₀)
    (hE : ∀ i, 0 ≤ E i) (hB : ∀ i, 0 ≤ B i)
    (heq : ∀ i ∈ surfaceCubes .d3 q O, e i = e₀)
    (hbq : ∀ i ∈ surfaceCubes .d3 q O, b i = b₀)
    (ha : a+t+u+1 ≤ C₁) (hv : v ≤ C₁) (hx : x ≤ C₁) (hy : y ≤ Cw) (hz : z ≤ Cw) :
    let X := surfaceCubes .d3 q O
    let s := (q:ℝ)/R
    firstPrice q R w a x y O E B + t/w * GlueAverage.area q R O +
      secondPrice q R w u v z (surfaceMean q O e) (surfaceMean q O b) O +
        1/w * GlueAverage.area q R O ≤
      (C₁/w+C₁*e₀+Cw*b₀)*s^2*X.card +
      C₁/s*(∑ i ∈ X, E i) + Cw/s*(∑ i ∈ X, min (B i) (s^3)) := by
  intro X s
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hr.le
  rw [← price_sum]
  have ht : ∀ d : ℝ, d/w * GlueAverage.area q R O = ∑ _ ∈ X, d/w*s^2 := by
    intro d
    rw [Finset.sum_const,nsmul_eq_mul]
    change d/w * ((X.card:ℝ)*s^2) = _
    ring
  rw [ht,ht,show (C₁/w+C₁*e₀+Cw*b₀)*s^2*X.card =
    ∑ _ ∈ X, (C₁/w+C₁*e₀+Cw*b₀)*s^2 by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]]
  unfold firstPrice
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,X,Dim.toNat]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [heq i hi,hbq i hi]
  have h₁ := mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add (div_le_div_of_nonneg_right ha hw.le)
      (mul_le_mul_of_nonneg_right hv he)) (mul_le_mul_of_nonneg_right hz hb)) (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hs) (hE i)
  have h₃ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy hs)
    (le_min (hB i) (pow_nonneg hs 3))
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  simp only [add_div, add_mul, s, show (3 : ℕ) - 1 = 2 by decide]
  exact le_of_eq (by ac_rfl)

end ExactHubbard.Coherent
