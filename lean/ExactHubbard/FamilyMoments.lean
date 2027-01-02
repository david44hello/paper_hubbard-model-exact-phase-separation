-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Posterior
public import ExactHubbard.FamilyPrices
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open Outside (unifSiteLaw untruncBadCharge)
variable [Mesh] {q : ℕ} {R w τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}
open Absorb
namespace FamilySample
variable (X : FamilySample l τ Z f)

def law (i : Fin X.n) : Law (Region d L) :=
  posterior l (X.v i) (mixRead l τ Z (X.v i) (X.s i) f) (X.ω i) (X.positive i)

def HolesExact : Prop :=
  ∀ w : Region d L → ℝ, X.ν.mean (fun i => (X.law i).mean w) =
    ∑ k, ∑ η, w (holes η) * ‖f k η‖^2

def indicator (Y : Region d L) (V : Region d L) := if V = Y then (1:ℝ) else 0

lemma holes_of_indicators (hτ : 0 < τ) (π : Law (Sites d L))
    (h : ∀ Y, X.Exact π (conditionalHoles l τ Z f (indicator Y))) : X.HolesExact := by
  have hh (Y : Region d L) :
      X.ν.mean (fun i => (X.law i).mean (indicator Y)) =
        ∑ k, ∑ η, indicator Y (holes η) * ‖f k η‖^2 := by
    rw [← mean_conditional l hτ π Z f (indicator Y),← h Y]
    simp only [avg,law,posterior_mean,conditionalHoles]
  intro w
  have hsum (V : Region d L) : ∑ Y, w Y * indicator Y V = w V := by simp [indicator]
  have hl (i : Fin X.n) : (X.law i).mean w =
      ∑ Y, w Y * (X.law i).mean (indicator Y) := by
    simp_rw [← Law.mean_scale,← Law.mean_sum,hsum]
  simp_rw [hl,Law.mean_sum,Law.mean_scale,hh,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,hsum]

lemma raw_occ (D : WeakExchange.Grid d L q) (R : ℝ) (a : Sites d L) (i : Fin X.n) :
    cubeOcc (X.raw i) D R a =
      (X.law i).mean (fun Y => blockCount (D.χ a) Y / (rhoStarConst d * ((q:ℝ)/R)^d.toNat)) :=
  posterior_cube D R a _ _ _ (X.positive i)

end FamilySample

def observedLayer (l : ℕ) (τ : ℝ) (Z : Region .d3 L) (f : ι → CWave .d3 L)
    (W : Window) (q : ℕ) (R μ δ : ℝ) (A I : Region .d3 L) : Observable .d3 L l τ :=
  fun v s ω => reducedPrice W R μ δ Iᶜ (psiHot q A) (psiHot_mem_Icc q A)
    (mixedPairObs l τ Z f v s ω)

structure FamilySample.Complete {Z : Region .d3 L} {f : ι → CWave .d3 L}
    (X : FamilySample l τ Z f) (K : Cells .d3 L R w) (W : Window) (q : ℕ) (μ δ η : ℝ) : Prop where
  holes : X.HolesExact
  loss : ∀ Y, X.Exact (unifSiteLaw .d3 L) (observedLoss l τ Z f Y)
  bad : ∀ Y, X.Exact (unifSiteLaw .d3 L) (observedBad l K τ η f Y)
  empty : ∀ Y, X.Exact (unifSiteLaw .d3 L) (observedEmpty l K τ η f Y)
  layer : ∀ A I, X.Exact (unifSiteLaw .d3 L) (observedLayer l τ Z f W q R μ δ A I)

/-- One sample preserves the entire distribution of hole sets and every
surface cost. The two geometric sets in the layer may be chosen afterwards. -/
theorem family_moments (l : ℕ) (hτ : 0 < τ) (Z : Region .d3 L) {f : ι → CWave .d3 L}
    (hf : ∑ i, nsq (f i) = 1) (K : Cells .d3 L R w) (W : Window) (q : ℕ) (μ δ η : ℝ) :
    ∃ X : FamilySample l τ Z f, X.Complete K W q μ δ η := by
  let π := unifSiteLaw .d3 L
  let A := Region .d3 L
  let F : A ⊕ A ⊕ A ⊕ A ⊕ (A × A) → Observable .d3 L l τ :=
    Sum.elim (fun Y => conditionalHoles l τ Z f (FamilySample.indicator Y)) <|
    Sum.elim (observedLoss l τ Z f) <|
    Sum.elim (observedBad l K τ η f) <|
    Sum.elim (observedEmpty l K τ η f) (fun p => observedLayer l τ Z f W q R μ δ p.1 p.2)
  have hi : ∀ j, SummableFamily l τ Z f (F j) := by
    rintro (Y | Y | Y | Y | ⟨B,I⟩)
    · exact summable_conditional l τ Z f (FamilySample.indicator Y)
    · exact summable_loss l τ Z f Y
    · exact summable_bad l K τ η f Z Y
    · exact summable_empty l K τ η f Z Y
    · exact summable_price l τ Z f W R μ δ Iᶜ (psiHot q B) (psiHot_mem_Icc q B)
  obtain ⟨X,hX⟩ := finite_family_law hτ π Z hf F hi
  exact ⟨X,X.holes_of_indicators hτ π (fun Y => hX (.inl Y)),
    fun Y => hX (.inr (.inl Y)),fun Y => hX (.inr (.inr (.inl Y))),
    fun Y => hX (.inr (.inr (.inr (.inl Y)))),
    fun B I => hX (.inr (.inr (.inr (.inr (B,I)))))⟩

end ExactHubbard.Coherent
