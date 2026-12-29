-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExcessError
public import ExactHubbard.WideFirst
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

namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexOrder
variable {L p l q n : ℕ} [NeZero L] [NeZero p]
    {R η τ C₂ w δ : ℝ} {K : Cells .d2 L R w} {W : Window}

open FixedU.Marginal PlanarStrip
variable {z : Sites .d2 L} {p₁ l₁ : ℕ} [NeZero p₁]

lemma occupation_bound (hq : 0 < q) (hL : 5*q ≤ L)
    (hr : CrudeApply.occR .d2 ≤ R) (hs : 1 ≤ (q:ℝ)/R)
    (z : V .d2 L) {f : Family (Fin n) L} (hf : nsq f = 1) :
    occupation .d2 (Absorb.fiveCube .d2 L q z) f ≤
      familyFive R q f z + 25*CrudeApply.occC .d2*((q:ℝ)/R)^2 := by
  let a := WeakExchange.stepBy (d := .d2) q z (fun _ => -((2:ℕ):ℤ))
  have hy : Absorb.fiveCube .d2 L q z = cube (5*q) a :=
    nearCube_eq_cube (d := .d2) (r := 2) hq hL z
  have hscale : ((5*q:ℕ):ℝ)/R = 5*((q:ℝ)/R) := by push_cast; ring
  have hl : 1 ≤ ((5*q:ℕ):ℝ)/R := by rw [hscale]; linarith
  have h := CrudeApply.occupation_cube (d := .d2) (by omega : 3 ≤ L) hL hr hl a f
  rw [← hy,hf,mul_one,hscale] at h
  rw [familyFive_eq]
  refine h.trans_eq ?_
  simp only [Dim.toNat]
  ring

def excessFactor (C₂ : ℝ) := 5*(1+C₂) + 75*CrudeApply.occC .d2

private lemma cap_error {X Y A K M t s C₂ : ℝ}
    (hX : X ≤ Y + δ*(2*K+3*M)) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    (hd : 0 ≤ δ) (hM : M ≤ K+25*CrudeApply.occC .d2*s^2)
    (h₂ : 0 ≤ C₂) (ht : t = max 0 (K-C₂*s^2)) :
    min (A+t+X) (s^2) ≤ min (A+t+Y) (s^2) + δ*excessFactor C₂*s^2 := by
  have hn : 0 ≤ excessFactor C₂ := by
    have := CrudeApply.occC_pos .d2
    unfold excessFactor
    positivity
  have he : 0 ≤ δ*excessFactor C₂*s^2 := by positivity
  by_cases h : s^2 ≤ A+t+Y
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (le_add_of_nonneg_right he)
  rw [min_eq_left (not_le.mp h).le]
  have hk : K ≤ (1+C₂)*s^2 := by
    rw [ht] at h
    linarith only [not_le.mp h,hY,hA,le_max_right 0 (K-C₂*s^2)]
  have hw : 2*K+3*M ≤ excessFactor C₂*s^2 := by
    unfold excessFactor
    linarith only [hM,hk]
  refine (min_le_left _ _).trans ?_
  linarith only [hX,mul_le_mul_of_nonneg_left hw hd]

set_option maxHeartbeats 1000000 in
theorem capped (h : Tests L p₁ l₁ q W R δ) (hd : 0 ≤ δ)
    (hr : 1 ≤ R) (hr' : CrudeApply.occR .d2 ≤ R)
    (hq : 4 ≤ q) (hL : 5*q ≤ L) (hs : 4*R ≤ (q:ℝ))
    (hdiv : q ∣ L) (hz : z ∈ corners .d2 L q) (h₂ : 0 ≤ C₂)
    (p l : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    {f : Family (Fin n) L} (hf : nsq f = 1) :
    let s := (q:ℝ)/R
    min (gamma p p₁ l l₁ q W K τ η C₂ f z) (s^2) ≤
      min (Planar.gamma p p₁ l l₁ q W K τ η C₂ (fun i x => f x i) z) (s^2) +
        δ*excessFactor C₂*s^2 := by
  intro s
  have h1 : 1 ≤ (q:ℝ)/R :=
    (le_div_iff₀ (zero_lt_one.trans_le hr)).mpr (by linarith only [hs,hr])
  exact cap_error (h.family hd hr hs hdiv hz f) (le_max_left _ _)
    (labelBad_nonneg p l q K τ η f z) hd
    (occupation_bound (by omega) hL hr' h1 z hf) h₂ (t := max 0 (familyFive R q f z-C₂*s^2)) rfl

end PlanarCost

end ExactHubbard.Coherent
