-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.FlexExchangeFixed
import Mathlib

/-! # Active exterior exchange at a fixed mesh translation -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex
open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable [Mesh] {d : Dim} {L l : ℕ} [NeZero L] {τ₀ : ℝ}

/-- Restrict the exchange deficit to the active exterior region. -/
lemma active_exchange_fixed (hl : 1 ≤ l) (h4lL : 4 * l + 1 < L) (hτ₀ : 0 < τ₀)
    (E Y_zone U₁ : Region d L) (hcov : E ∩ Y_zone ⊆ U₁) (hU₁_sub_Y : U₁ ⊆ Y_zone)
    (f : TJConf (Sites d L) → ℂ) (v : Sites d L) :
    (∑ s : Outcome d L l τ₀ v,
      ∫ ω, spinLabelWeight d L l v (readWave d L l τ₀ v Y_zone s f) ω *
        (exchangeDensity d.toNat * (((lowExchangeRegion d L l τ₀ v Y_zone s) ∩ E).card : ℝ))
        ∂allMeasure (Sites d L) (Sites d L)) ≤
    (exchangeDensity d.toNat * ((E ∩ Y_zone).card : ℝ) * nsq f -
      singlets d (E ∩ Y_zone) f) +
      (((boundary d L E).card : ℝ) + 4 * ((boundary d L U₁).card : ℝ) +
        (3 / 2) * ((wallBondsFrom d L l v (E ∩ Y_zone)).card : ℝ) +
        d.toReal * ((((E ∩ Y_zone).filter fun z =>
          ¬(fullCell l v (cellIdx l v z) ⊆ E ∩ Y_zone)).card : ℝ)) +
        d.toReal * τ₀ * ((E ∩ Y_zone).card : ℝ) +
        4 * d.toReal * (L : ℝ) ^ (d.toNat - 1)) * nsq f := by
  have hmask : (E ∩ Y_zone) ∩ Y_zone = E ∩ Y_zone :=
    Finset.inter_eq_left.mpr Finset.inter_subset_right
  have hlow (s : Outcome d L l τ₀ v) :
      lowExchangeRegion d L l τ₀ v Y_zone s ∩ (E ∩ Y_zone) =
        lowExchangeRegion d L l τ₀ v Y_zone s ∩ E := by
    ext z
    simp only [lowExchangeRegion, Finset.mem_inter]
    tauto
  have h := exterior_exchange_fixed hl h4lL hτ₀ (E ∩ Y_zone) Y_zone U₁
    (by simpa only [hmask] using hcov) hU₁_sub_Y f v
  simp only [hmask, hlow] at h
  have hsub : boundary d L (E ∩ Y_zone) ⊆
      boundary d L E ∪ boundary d L U₁ := by
    intro e
    simp only [boundary, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_compl]
    rintro ⟨⟨hx, hy⟩, hadj⟩
    by_cases hyE : e.2 ∈ E
    · exact Or.inr ⟨⟨hcov hx, fun hu =>
        hy (Finset.mem_inter.mpr ⟨hyE, hU₁_sub_Y hu⟩)⟩, hadj⟩
    · exact Or.inl ⟨⟨(Finset.mem_inter.mp hx).1, hyE⟩, hadj⟩
  have hb : ((boundary d L (E ∩ Y_zone)).card : ℝ) ≤
      ((boundary d L E).card : ℝ) + ((boundary d L U₁).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg f)))
  linarith only [hb]

end WeakExchange.Flex
