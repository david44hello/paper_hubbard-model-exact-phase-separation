-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GivenPrices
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
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
open Join Restore
variable {L p p₁ q l l₁ kc n j : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B δ : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {C₁ Cw H u v r : ℝ}

lemma replace_prices {ι : Type} (X : Finset ι) {s M : ℝ}
    (hs : 0 < s) (hw : 0 < w) (hc : 0 ≤ Cw) (hu : 0 ≤ u)
    (hδ : Cw*δ*(75*B + excessFactor C₂) ≤ 1/w)
    (e d d' : ι → ℝ)
    (h : ∀ i ∈ X, min (d i) (s^2) ≤ min (d' i) (s^2) + δ*excessFactor C₂*s^2)
    (hM : M ≤ (C₁/w+C₁*u+Cw*v+Cw*(r+75*δ*B))*s*X.card +
      C₁/s * (∑ i ∈ X, e i) + Cw/s * (∑ i ∈ X, min (d i) (s^2))) :
    M ≤ ((C₁+1)/w+(C₁+1)*u+Cw*v+Cw*r)*s*X.card +
      C₁/s * (∑ i ∈ X, e i) + Cw/s * (∑ i ∈ X, min (d' i) (s^2)) := by
  have hsum := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
  have he := mul_le_mul_of_nonneg_left hsum (div_nonneg hc hs.le)
  have ht : Cw/s * ((X.card:ℝ)*(δ*excessFactor C₂*s^2)) =
      Cw*δ*excessFactor C₂*s*X.card := by field_simp
  rw [mul_add,ht] at he
  have hfee := mul_le_mul_of_nonneg_right (add_le_add hδ hu)
    (mul_nonneg hs.le (Nat.cast_nonneg (α := ℝ) X.card))
  rw [add_div]
  linarith only [he,hM,hfee]

def price (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (O : Region .d2 L) (τ η C₁ Cw C₂ : ℝ)
    (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n) (φ : Recorded .d2 L j) :=
  let s := (q:ℝ)/R
  let X := surfaceCubes .d2 q O
  let Y := ψ.waves g
  let Z := φ.waves g
  ((C₁+1)/w+(C₁+1)*Planar.ref p l q K τ η Z true+Cw*Planar.ref p l q K τ η Z false+
    Cw*Planar.refExcess p₁ l₁ q W R Z)*s*(X.card:ℝ) +
    C₁/s * (∑ i ∈ X, Planar.measured p l K τ η Y (enlarged .d2 L q i) true) +
    Cw/s * (∑ i ∈ X, min (Planar.gamma p p₁ l l₁ q W K τ η C₂ Y i) (s^2))

end PlanarCost

end ExactHubbard.Coherent
