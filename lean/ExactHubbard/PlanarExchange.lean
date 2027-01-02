-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarLayerDefs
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

open Filter Topology MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Leaf2D SquareTJ.Statements2D SquareTJ.NoReadLaw2D
open SquareTJ.ReductionStep1_2D SquareTJ.OutsideCut2D SquareTJ.PartitionQbar2D
open SquareTJ.PartitionKinetic2D SquareTJ.CubeColoring2D SquareTJ.Reduction2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open SquareTJ.PlanarZ
variable {L q : ℕ} [NeZero L]
open WeakExchange.Outside

def Thin (l q : ℕ) (R τ δ : ℝ) : Prop :=
  τ + 1/(l:ℝ) + (l:ℝ)/(q:ℝ) ≤ 2*δ ∧ 12 * ((l:ℝ)/R) * ((q:ℝ)/R) ≤ 1

lemma exchange_scale {V R a s b z N d C Y : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (hz : 0 ≤ z) (hN : z ≤ N) (hd : 0 ≤ d)
    (ha : a ≤ 2*d) (hb : b ≤ 1)
    (h : V - C*(a*(s*R)^2 + b*R^2)*z - Y ≤ 0) :
    (R^2)⁻¹*V - C*(2*d)*s^2*N - C*N - Y/R^2 ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_right ha (sq_nonneg (s*R))
  have h2 := mul_le_mul_of_nonneg_right hb (sq_nonneg R)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add h1 h2) hN hz
    (by positivity)) hC
  rw [← div_eq_inv_mul]
  field_simp
  linarith only [h,hm]

theorem one_exchange {p l : ℕ} [NeZero p] {R τ δ N : ℝ} (hR : 0 < R)
    (hL : IsEvenTorusSize L) (D : WeakExchange.Grid .d2 L q) (hp : CellParams L p l)
    (hl : 2*l ≤ q) (hL' : 4*l+1 < L) (hτ : 0 ≤ τ) (hd : 0 ≤ δ) (ht : Thin l q R τ δ)
    (B I S : Region .d2 L) (hS : S ⊆ corners .d2 L q)
    (hcov : (I ∪ B)ᶜ ⊆ S.biUnion (enlarged .d2 L q))
    (hrim : ∀ x ∈ rim .d2 (I ∪ B) ∪ rim .d2 (I ∪ B)ᶜ, siteCorner q x ∈ S)
    (hplanes : ∀ z ∈ S, ∀ j, ((planes .d2 (I ∪ B) (cube q z) j).card:ℝ) ≤ 12)
    (f : CWave .d2 L) (hN : (S.card:ℝ)*nsq f ≤ N) :
    partSingleMean2DC p l f (fun P ω =>
      exchangeDensity 2 * (((mask τ P Bᶜ ω) ∩ Iᶜ).card : ℝ)/R^2) -
      step1ExConst2D * (2*δ) * ((q:ℝ)/R)^2 * N - step1ExConst2D*N - (8*(L:ℝ)/R^2)*nsq f ≤
    exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ)/R^2 * nsq f - singlets .d2 (Iᶜ ∩ Bᶜ) f/R^2 := by
  have he := masked_exchange hL D hp hl hL' hτ B I S hS hcov hrim hplanes f
  let s := (q:ℝ)/R
  let V := partSingleMean2DC p l f (fun P ω =>
    exchangeDensity 2 * (((mask τ P Bᶜ ω) ∩ Iᶜ).card : ℝ))
  let Y := 8*(L:ℝ)*nsq f + exchangeDensity 2*((Iᶜ ∩ Bᶜ).card:ℝ)*nsq f -
    singlets .d2 (Iᶜ ∩ Bᶜ) f
  have ha := exchange_scale (V := V) (Y := Y) (s := s) hR step1ExConst2D_pos.le
    (mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg f)) hN hd ht.1 ht.2 (by
      unfold V Y s
      rw [div_mul_cancel₀ _ hR.ne',show 12*((l:ℝ)/R)*((q:ℝ)/R)*R^2 = 12*l*q by field_simp]
      linarith only [he])
  simp_rw [show ∀ x:ℝ, x/R^2 = (R^2)⁻¹*x from fun _ => div_eq_inv_mul ..]
  rw [partSingleMean2D_scale]
  unfold V Y s at ha
  rw [div_eq_inv_mul _ (R^2)] at ha
  linarith only [ha]


set_option maxHeartbeats 1800000 in
theorem averaged_exchange {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁] {R τ δ N : ℝ}
    (hR : 0 < R) (hL : IsEvenTorusSize L) (D : WeakExchange.Grid .d2 L q)
    (hp : CellParams L p l) (hp₁ : CellParams L p₁ l₁)
    (hl : 2*l ≤ q) (hl₁ : 2*l₁ ≤ q) (hL' : 4*l+1 < L) (hL₁ : 4*l₁+1 < L)
    (hτ : 0 ≤ τ) (hd : 0 ≤ δ) (ht : Thin l q R τ δ) (ht₁ : Thin l₁ q R τ δ)
    (B S : Region .d2 L) (π : WeakExchange.Law (Region .d2 L)) (hS : S ⊆ corners .d2 L q)
    (hcov : ∀ I, 0 < π.weight I → (I ∪ B)ᶜ ⊆ S.biUnion (enlarged .d2 L q))
    (hgeom : ∀ I, 0 < π.weight I →
      (∀ x ∈ rim .d2 (I ∪ B) ∪ rim .d2 (I ∪ B)ᶜ, siteCorner q x ∈ S) ∧
      (∀ z ∈ S, ∀ j, ((planes .d2 (I ∪ B) (cube q z) j).card:ℝ) ≤ 12))
    (f : CWave .d2 L) (hN : (S.card:ℝ)*nsq f ≤ N) :
    π.mean (twoVolume p p₁ l l₁ R τ Bᶜ f) - step1ExConst2D * (2*δ) * ((q:ℝ)/R)^2 * N -
      step1ExConst2D*N - (8*(L:ℝ)/R^2)*nsq f ≤
    π.mean (fun I => exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ)/R^2 * nsq f -
      singlets .d2 (Iᶜ ∩ Bᶜ) f/R^2) := by
  have h (I) (hi : 0 < π.weight I) :
      twoVolume p p₁ l l₁ R τ Bᶜ f I - step1ExConst2D * (2*δ) * ((q:ℝ)/R)^2 * N -
        step1ExConst2D*N - (8*(L:ℝ)/R^2)*nsq f ≤
      exchangeDensity 2 * ((Iᶜ ∩ Bᶜ).card:ℝ)/R^2 * nsq f - singlets .d2 (Iᶜ ∩ Bᶜ) f/R^2 := by
    obtain ⟨hrim,hpl⟩ := hgeom I hi
    have ha := one_exchange hR hL D hp hl hL' hτ hd ht B I S hS (hcov I hi) hrim hpl f hN
    have hb := one_exchange hR hL D hp₁ hl₁ hL₁ hτ hd ht₁ B I S hS (hcov I hi) hrim hpl f hN
    simp only [twoVolume,noReadLabelMean2DC,selected]
    linarith only [ha,hb]
  have hm := π.mean_le h
  unfold Law.mean at hm ⊢
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,π.total,one_mul] at hm ⊢
  exact hm

end PlanarCost

end ExactHubbard.Coherent
