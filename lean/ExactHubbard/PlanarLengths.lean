-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarReference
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
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]

def Fits (R : ℝ) (l : ℕ) :=
  R ^ ((1:ℝ)/3 + 1/10) ≤ (l:ℝ) ∧ (l:ℝ) ≤ R ^ (1-(1:ℝ)/10)

lemma fits_bounds {R : ℝ} {l s : ℕ} (hR : 1 ≤ R) (hl : Fits R l)
    (hs : R ^ (1-(1:ℝ)/10/2) ≤ (s:ℝ)) (hs' : (s:ℝ) ≤ R) :
    let r := R ^ (-((1:ℝ)/20))
    1 ≤ l ∧ 1 ≤ s ∧ (l:ℝ) ≤ R ∧ 1/(l:ℝ) ≤ r ∧ (l:ℝ)/R ≤ r ∧ (l:ℝ)/(s:ℝ) ≤ r := by
  intro r
  have hr := zero_lt_one.trans_le hR
  have h₁ : 1 ≤ (l:ℝ) := (Real.one_le_rpow hR (by norm_num)).trans hl.1
  have h₂ : 1 ≤ (s:ℝ) := (Real.one_le_rpow hR (by norm_num)).trans hs
  have hs0 := zero_lt_one.trans_le h₂
  have h₃ : (l:ℝ) ≤ R := hl.2.trans (Real.rpow_le_self_of_one_le hR (by norm_num))
  have h₄ : (l:ℝ)/(s:ℝ) ≤ r := by
    refine (div_le_div₀ (by positivity) hl.2 (Real.rpow_pos_of_pos hr _) hs).trans_eq ?_
    rw [← Real.rpow_sub hr]
    unfold r
    congr 1
    norm_num
  refine ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,h₃,?_,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hs0 hs').trans h₄,h₄⟩
  unfold r
  rw [Real.rpow_neg hr.le]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hr ((1:ℝ)/20))
    ((Real.rpow_le_rpow_of_exponent_le hR (by norm_num)).trans hl.1) |>.trans_eq (by rw [one_div])

lemma rate_rewrite {R τ μ d : ℝ} (hr : 0 < R) (W : Window) (l : ℕ) :
    kinRate W l R μ d τ = d +
      (8*(1+1/d) * (((l:ℝ)/(W.s:ℝ))^2) + max 0 (R^2*μ) * (((l:ℝ)/R)^2)) *
        (partLossConst/τ^2) := by
  have he : (R / (W.s:ℝ))^2 * ((l:ℝ)/R)^2 = ((l:ℝ)/(W.s:ℝ))^2 := by
    rw [← mul_pow,mul_comm,div_mul_div_cancel₀ hr.ne']
  unfold kinRate lossRate
  rw [← he]
  ring

def RateConditions (L q l : ℕ) (W : Window) (R μ τ d e F : ℝ) : Prop :=
  kinRate W l R μ d τ ≤ e ∧ F * lossRate l R τ ≤ e ∧ volRate l q L τ ≤ e

set_option maxHeartbeats 1800000 in
lemma rates_eventually {τ e F : ℝ} (he : 0 < e) (ht : 0 < τ)
    (hτ : step1ExConst2D*τ ≤ e/4) :
    ∀ᶠ R : ℝ in atTop, ∀ (l q : ℕ) (W : Window), Fits R l → R ≤ (q:ℝ) →
      R ^ (1-(1:ℝ)/10/2) ≤ (W.s:ℝ) → (W.s:ℝ) ≤ R →
      ∀ μ : ℝ, |R^2*μ| ≤ kappaConst .d2+1 →
      ∀ᶠ L : ℕ in atTop, RateConditions L q l W R μ τ (e/2) e F := by
  let r := fun R : ℝ => R ^ (-((1:ℝ)/20))
  let c := partLossConst / τ^2
  let H := 8*(1+1/(e/2))
  let B := kappaConst .d2+1
  have hr : Tendsto r atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)
  have hr2 : Tendsto (fun R => (r R)^2) atTop (𝓝 0) := by simpa using hr.pow 2
  have he1 : Tendsto (fun R => (H+B)*c*(r R)^2) atTop (𝓝 0) := by simpa using hr2.const_mul ((H+B)*c)
  have he2 : Tendsto (fun R => |F| * c*(r R)^2) atTop (𝓝 0) := by simpa using hr2.const_mul (|F| * c)
  have he3 : Tendsto (fun R => 2*step1ExConst2D*r R) atTop (𝓝 0) := by
    simpa using hr.const_mul (2*step1ExConst2D)
  have h8 : Tendsto (fun L : ℕ => 8/(L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ),he1.eventually (gt_mem_nhds (half_pos he)),
    he2.eventually (gt_mem_nhds he),he3.eventually (gt_mem_nhds (by positivity : 0 < e/4))]
    with R hR h1 h2 h3
  intro l q W hl hq hs hs' μ hμ
  have hr0 := zero_lt_one.trans_le hR
  obtain ⟨_,_,_,hl1,hl2,hl3⟩ := fits_bounds hR hl hs hs'
  have hq' := (div_le_div_of_nonneg_left (Nat.cast_nonneg l) hr0 hq).trans hl2
  have hc : 0 ≤ c := div_nonneg partLossConst_pos.le (sq_nonneg _)
  have hH : 0 ≤ H := by unfold H; positivity
  have hB : 0 ≤ B := add_nonneg (Sec1.kappaConst_pos .d2).le zero_le_one
  have hm : max 0 (R^2*μ) ≤ B := max_le hB ((le_abs_self _).trans hμ)
  have hx := pow_le_pow_left₀ (by positivity) hl2 2
  have hy := pow_le_pow_left₀ (by positivity) hl3 2
  filter_upwards [h8.eventually (gt_mem_nhds (half_pos he))] with L hL
  refine ⟨?_,?_,?_⟩
  · rw [rate_rewrite hr0]
    have hh := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hy hH) (mul_le_mul hm hx (sq_nonneg _) hB)) hc
    change (H+B)*c*(r R)^2 < e/2 at h1
    change e/2 + (H * _ + _ * _) * c ≤ e
    unfold r at h1
    linarith only [hh,h1]
  · have hh := mul_le_mul (le_abs_self F) (mul_le_mul_of_nonneg_left hx hc)
      (mul_nonneg hc (sq_nonneg _)) (abs_nonneg _)
    exact hh.trans (by rw [← mul_assoc]; exact h2.le)
  unfold volRate
  change 2*step1ExConst2D*r R < e/4 at h3
  unfold r at h3
  linarith only [hτ,hL,h3,mul_le_mul_of_nonneg_left hl1 step1ExConst2D_pos.le,
    mul_le_mul_of_nonneg_left hq' step1ExConst2D_pos.le]

end PlanarCost

end ExactHubbard.Coherent
