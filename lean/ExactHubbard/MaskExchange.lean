-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Two disjoint interiors in the smooth reduction of FixedU.FlexReduction.
module

public import FixedU.FlexReduction
import all WeakExchange.Outside
import Mathlib


@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open WeakExchange.Outside
open Filter Topology MeasureTheory HubbardCoexistence HubbardCoexistence.Phys
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure
open HubbardCoexistence.Phys.Plaquette
open HubbardFerro HubbardSurface HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

theorem mask_exchange (d : Dim) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ [Mesh] (L q l N_read : ℕ) [NeZero L] [NeZero N_read] (_D : Grid d L q)
        {τ₀ A : ℝ} {u : Sites d L → Kind},
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q → q ≤ L → 4 * l + 1 < L →
        0 < τ₀ → 0 ≤ A →
        ∀ (I B : Region d L) (S₁ S_surf : Finset (Sites d L)),
        Bᶜ ⊆ nonVoidZone d L q u →
        S₁ ⊆ nonVoidCubes d L q u →
        Iᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q) →
        S_surf ⊆ corners d L q →
        (∀ x ∈ rim d (I ∪ B) ∪ rim d (I ∪ B)ᶜ, siteCorner q x ∈ S_surf) →
        (∀ z ∈ S_surf, ∀ j, ((planes d (I ∪ B) (cube q z) j).card : ℝ) ≤ A) →
        ∀ (f : CWave d L),
        labelMean d L l τ₀ (unifSiteLaw d L) Bᶜ f
          (fun v s _ => exchangeDensity d.toNat *
            (((lowExchangeRegion d L l τ₀ v Bᶜ s) ∩ Iᶜ).card : ℝ)) -
          C₁ * ((τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ)) *
            (q : ℝ) ^ d.toNat * (S₁.card : ℝ) +
            A * (l : ℝ) * (q : ℝ) ^ (d.toNat - 1) * (S_surf.card : ℝ)) * nsq f -
          4 * d.toReal * (L : ℝ) ^ (d.toNat - 1) * nsq f ≤
        exchangeDensity d.toNat * ((Iᶜ ∩ Bᶜ).card : ℝ) * nsq f - singlets d (Iᶜ ∩ Bᶜ) f := by
  obtain ⟨C,hC,h⟩ := exterior_exchange_step1 d
  refine ⟨C,hC,?_⟩
  intro inst L q l N i j D τ A u hN hl h2 hq hL ht hA I B S₁ S₂ hB hs hc hs' hr hp f
  have he : (I ∪ B)ᶜ ∩ nonVoidZone d L q u = Iᶜ ∩ Bᶜ := by
    rw [Finset.compl_union,Finset.inter_assoc,Finset.inter_eq_left.mpr hB]
  have hh : (I ∪ B)ᶜ ∩ nonVoidZone d L q u ⊆ S₁.biUnion (enlarged d L q) := by
    rw [he]
    exact (Finset.inter_subset_inter (Finset.Subset.refl _) hB).trans hc
  have hi := h L q l N D hN hl h2 hq hL ht hA (I ∪ B) S₁ S₂ hs hh hs' hr hp f
  have hm (v) (s : Outcome d L l τ v) :
      lowExchangeRegion d L l τ v (nonVoidZone d L q u) s ∩ (I ∪ B)ᶜ =
        lowExchangeRegion d L l τ v Bᶜ s ∩ Iᶜ := by
    unfold lowExchangeRegion
    rw [Finset.inter_assoc,Finset.inter_comm (nonVoidZone d L q u),he]
    rw [Finset.inter_comm Iᶜ,Finset.inter_assoc]
  simp_rw [he,hm] at hi
  simpa only [labelMean,readWave] using hi

end WeakExchange.Flex
