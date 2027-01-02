-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The weighted estimate from FlexLeakLaw with a spatial mask containing all vacancies.
module

public import WeakExchange.FlexMesh
public import FixedU.FlexLeakLaw
import Mathlib

/-! # Section 4 leakage after averaging the coherent spin labels -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open HubbardTexture (sq2)
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder
open scoped Classical

theorem weighted_mask (d : Dim) :
    ∃ C : ℝ, 0 < C ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (D : Grid d L q)
        {τ₀ R r L_ϕ : ℝ} {Z : Region d L},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L →
        20 * (2 * l + 2) ≤ L →
        0 < τ₀ → 0 < R → 0 ≤ L_ϕ →
        (loopLen d.toNat (2 * l) : ℝ) ≤ r →
        ∀ (v : Sites d L) (A : Region d L)
        (ϕ : Sites d L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0 : ℝ) 1),
        (∀ x, ϕ x ≠ 0 → x ∈ A) →
        (∀ x y : Sites d L, (torusGraph d.toNat L).Adj x y → |ϕ y - ϕ x| ≤ L_ϕ) →
        ∀ {f : CWave d L},
        (∀ x, Exclusion.siteWt f x ≠ 0 → x ∈ Z) →
        (∑ s : Outcome d L l τ₀ v,
          ∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Z s f) ω *
            (scalePair (rawPair d L l v (readWave d L l τ₀ v Z s f) ω)
              ϕ hϕ).localTrace
              (lowExchangeRegion d L l τ₀ v Z s)ᶜ
            ∂allMeasure (Sites d L) (Sites d L)) ≤
        (C / τ₀) * ((l : ℝ) / R) ^ 2 * weightedKinetic d R ϕ f +
          (C / τ₀) * (l : ℝ) ^ 4 * L_ϕ ^ 2 * occupation d (thicken d r A) f +
          (13 / (τ₀ * (N_read : ℝ))) * weightedOccupation ϕ f := by
  obtain ⟨C,hC,h⟩ := Reading.weighted_leakage_of_mask d
  refine ⟨C,hC,?_⟩
  intro _ L q l N _ _ D τ₀ R r lip Z _ hl _ _ hL ht hR hlip0 hr v A ϕ hϕ hsupp hlip f hfits
  have hlL : l ≤ L := by omega
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (weightedOccupation_nonneg ..))
  have hmain := h ht hl hL hr hR hlip0 (parts_disjoint v) (parts_card hl hlL v)
    (parts_diam hl hlL v) A ϕ f hsupp hlip (fun x _ _ => parts_cover v x)
    (lowExchangeRegion d L l τ₀ v Z)
    (fun s x hx hs => Finset.mem_inter.mpr ⟨hs,hfits x hx⟩)
  refine le_trans (le_of_eq ?_) hmain
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_scaled_trace_at]
  exact Finset.sum_congr rfl fun x _ =>
    rfl

end WeakExchange.Flex
