-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarMask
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
variable {p l p₁ l₁ q : ℕ} [NeZero p] [NeZero p₁] {R τ δ w μ : ℝ}
    {f : CWave .d2 L} {B : Region .d2 L}

def mask (τ : ℝ) (P : PartDraw .d2 L p l) (Z : Region .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) :=
  partNoReadRegion τ P Finset.univ ω ∩ Z

lemma masked_integrable (τ : ℝ) (P : PartDraw .d2 L p l)
    (Z : Region .d2 L) (φ : TJConf (Sites .d2 L) → ℂ)
    (u : Sites .d2 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (W : Window) (R μ : ℝ) (Y : Region .d2 L) :
    let pf := fun ω => Absorb.scalePair (partTruncPair P (mask τ P Z ω) φ ω) u hu
    let m := allMeasure (Sites .d2 L) (CellIndex .d2 p)
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).localTrace Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).q W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).qbar W R Y) m ∧
    Integrable (fun ω => partSpinLabelWeight P φ ω * (pf ω).excess W R μ Y) m := by
  intro pf m
  refine ⟨integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P (Ω₀ ∩ Z) φ ω) u hu).localTrace Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P (Ω₀ ∩ Z) φ u hu W R μ Y).1),
    integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P (Ω₀ ∩ Z) φ ω) u hu).q W R Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P (Ω₀ ∩ Z) φ u hu W R μ Y).2.1),
    integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P (Ω₀ ∩ Z) φ ω) u hu).qbar W R Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P (Ω₀ ∩ Z) φ u hu W R μ Y).2.2.1),
    integrable_part_by_region τ P Finset.univ (fun Ω₀ ω =>
      partSpinLabelWeight P φ ω * (Absorb.scalePair (partTruncPair P (Ω₀ ∩ Z) φ ω) u hu).excess W R μ Y)
      (fun Ω₀ => (integrable_part_scalePair_truncPair_all P (Ω₀ ∩ Z) φ u hu W R μ Y).2.2.2)⟩


theorem weighted_loss (D : WeakExchange.Grid .d2 L q) (hf : occupation .d2 B f = 0)
    (hp : CellParams L p l) (h2l : 2*l ≤ q) (hsize : 100*l+6 < L) (hτ : 0 < τ)
    (hR : 0 < R) (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) :
    partSingleMean2DC p l f (fun P ω =>
      (Absorb.scalePair (partRawPair P f ω) ϕ hϕ).localTrace (mask τ P Bᶜ ω)ᶜ) ≤
      lossRate l R τ * Absorb.ZCase.weightedKinetic .d2 R ϕ f := by
  have h := partSingleMean2D_weighted_traceLoss_le D (M := 0) (allowed_unread D 1 1 f)
    hp h2l hsize hτ hR ϕ hϕ
  dsimp only at h
  rw [nonVoidZone_unread D.positive] at h
  refine le_trans (le_of_eq ?_) h
  refine congrArg (partSingleMean2DC p l f) (funext fun P => funext fun ω => ?_)
  exact restricted_trace hf P ω Finset.univ (partNoReadRegion τ P Finset.univ ω) ϕ hϕ

theorem masked_exchange (hL : IsEvenTorusSize L) (D : WeakExchange.Grid .d2 L q)
    (hp : CellParams L p l) (h2l : 2*l ≤ q) (h4l : 4*l+1 < L) (hτ : 0 ≤ τ)
    (B I S : Region .d2 L) (hS : S ⊆ corners .d2 L q)
    (hcov : (I ∪ B)ᶜ ⊆ S.biUnion (enlarged .d2 L q))
    (hrim : ∀ x ∈ rim .d2 (I ∪ B) ∪ rim .d2 (I ∪ B)ᶜ, siteCorner q x ∈ S)
    (hplanes : ∀ z ∈ S, ∀ j, ((planes .d2 (I ∪ B) (cube q z) j).card:ℝ) ≤ 12)
    (f : CWave .d2 L) :
    partSingleMean2DC p l f (fun P ω =>
      exchangeDensity 2 * (((mask τ P Bᶜ ω) ∩ Iᶜ).card : ℝ)) -
      step1ExConst2D * ((τ + 1/(l:ℝ) + (l:ℝ)/(q:ℝ)) * (q:ℝ)^2 * (S.card:ℝ) +
        12 * (l:ℝ) * (q:ℝ) * (S.card:ℝ)) * nsq f - 8 * (L:ℝ) * nsq f ≤
      exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ) * nsq f - singlets .d2 (Iᶜ ∩ Bᶜ) f := by
  have h := partSingleMean2D_exterior_exchange_step1_2d hL D hp (u := fun _ => Kind.unread)
    h2l (Nat.le_of_dvd (NeZero.pos L) D.divides) h4l hτ (by norm_num : (0:ℝ) ≤ 12)
    (I ∪ B) S S (fun _ hx => Finset.mem_filter.mpr ⟨hS hx,by exact (by decide : Kind.unread ≠ Kind.void)⟩)
    (Finset.inter_subset_left.trans hcov) hS hrim hplanes f
  dsimp only at h
  have hi : (I ∪ B)ᶜ = Iᶜ ∩ Bᶜ := by ext; simp
  rw [nonVoidZone_unread D.positive,Finset.inter_univ,hi] at h
  have he (A : Region .d2 L) : A ∩ Bᶜ ∩ Iᶜ = A ∩ (Iᶜ ∩ Bᶜ) := by
    rw [Finset.inter_assoc,Finset.inter_comm Bᶜ Iᶜ]
  simp only [mask,he]
  exact h

end PlanarCost

end ExactHubbard.Coherent
