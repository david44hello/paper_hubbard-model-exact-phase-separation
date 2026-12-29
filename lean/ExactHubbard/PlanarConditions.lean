-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarExchange
public import ExactHubbard.PlanarLengths
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable [NeZero p] [NeZero p₁] {W : Window}

structure LayerConditions (L p p₁ l l₁ q : ℕ) [NeZero L] [NeZero p] [NeZero p₁]
    (W : Window) (R w m μ δ τ : ℝ) : Prop where
  even : IsEvenTorusSize L
  small : CellParams L p l
  large : CellParams L p₁ l₁
  geometry : NoReadGeometry2D R w q l l₁
  alpha : W.α = alphaMin2D
  width : R ≤ (q:ℝ)
  tolerance : δ ∈ Set.Ioc (0:ℝ) (1/2)
  threshold : 0 < τ
  stop : W.stop ≤ q
  big : 14*q ≤ L
  bigSmall : 100*l+6 < L
  bigLarge : 100*l₁+6 < L
  slope : |m - R^2*μ| ≤ δ/100
  chemical : |R^2*μ| ≤ kappaConst .d2 + 1
  stop_price : (728 ^ 3 / (δ / 100) ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ)) ≤ 1
  truncation : 8 * (1 + 1 / (δ / 100)) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / (W.s : ℝ)) ^ 2 + ((l₁ : ℝ) / (W.s : ℝ)) ^ 2) ≤ δ / 100
  loss : (kappaConst .d2 + 2) * (partLossConst / τ ^ 2) *
      (((l : ℝ) / R) ^ 2 + ((l₁ : ℝ) / R) ^ 2) ≤ δ / 100
  test : Tests L p l q W R (δ/100)
  test' : Tests L p₁ l₁ q W R (δ/100)
  thin : Thin l q R τ δ
  thin' : Thin l₁ q R τ δ

end ExactHubbard.Layout
