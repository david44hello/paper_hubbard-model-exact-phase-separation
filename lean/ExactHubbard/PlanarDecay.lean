-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarLengths
public import ExactHubbard.PlanarExchange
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

theorem eventual_losses {δ τ S : ℝ} (hd : 0 < δ) (ht : 0 < τ) (htd : τ ≤ δ) (hs : 1 ≤ S) :
    ∀ᶠ R : ℝ in atTop, ∀ (q l l₁ : ℕ) (W : Window),
      Fits R l → Fits R l₁ → R ≤ (q:ℝ) → (q:ℝ)/R ≤ S →
      R ^ (1-(1:ℝ)/10/2) ≤ (W.s:ℝ) → (W.s:ℝ) ≤ R →
      Thin l q R τ δ ∧ Thin l₁ q R τ δ ∧
      8 * (1 + 1 / (δ / 100)) * (partLossConst / τ ^ 2) *
        (((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2) ≤ δ / 100 ∧
      (kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
        (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) ≤ δ / 100 := by
  let r := fun R : ℝ => R ^ (-((1:ℝ)/20))
  let a := 8 * (1 + 1 / (δ / 100)) * (partLossConst / τ ^ 2)
  let c := (kappaConst .d2 + 2) * (partLossConst / τ ^ 2)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)
  have hsum : Tendsto (fun R => (r R)^2+(r R)^2) atTop (𝓝 0) := by
    simpa using (hr.pow 2).add (hr.pow 2)
  have hδ : 0 < δ/100 := by positivity
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one hs
  have ht' : 0 < 1/(12*S) := by positivity
  have ha : 0 < a := by have := partLossConst_pos; unfold a; positivity
  have hc : 0 < c := by
    have := partLossConst_pos
    have := Sec1.kappaConst_pos .d2
    unfold c
    positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),hr.eventually (gt_mem_nhds (half_pos hd)),
    hr.eventually (gt_mem_nhds ht'),hsum.eventually (gt_mem_nhds (div_pos hδ ha)),
    hsum.eventually (gt_mem_nhds (div_pos hδ hc))] with R hR h1 h2 h3 h4
  intro q l l₁ W hl hl₁ hq hS' hW hW'
  have hr0 := zero_lt_one.trans_le hR
  have htj (j : ℕ) (hj : Fits R j) : Thin j q R τ δ ∧
      ((j:ℝ)/R)^2 ≤ (r R)^2 ∧ ((j:ℝ)/(W.s:ℝ))^2 ≤ (r R)^2 := by
    obtain ⟨_,_,_,hjr,hrj,hjs⟩ := fits_bounds hR hj hW hW'
    refine ⟨⟨?_,?_⟩,pow_le_pow_left₀ (by positivity) hrj 2,pow_le_pow_left₀ (by positivity) hjs 2⟩
    · have hv := (div_le_div_of_nonneg_left (Nat.cast_nonneg j) hr0 hq).trans hrj
      change r R < δ/2 at h1
      unfold r at h1
      linarith only [hv,hjr,h1,htd]
    · have ht2 := (le_div_iff₀ (by positivity : 0 < 12*S)).mp h2.le
      have hk := mul_le_mul hrj hS' (by positivity) (by positivity)
      unfold r at ht2
      linarith only [ht2,hk]
  obtain ⟨h₁,h₂,h₃⟩ := htj l hl
  obtain ⟨h₄,h₅,h₆⟩ := htj l₁ hl₁
  exact ⟨h₁,h₄,(mul_le_mul_of_nonneg_left (add_le_add h₃ h₆) ha.le).trans
    ((le_div_iff₀' ha).mp h3.le),(mul_le_mul_of_nonneg_left (add_le_add h₂ h₅) hc.le).trans
    ((le_div_iff₀' hc).mp h4.le)⟩

end PlanarCost

end ExactHubbard.Coherent
