-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarMasked
public import ExactHubbard.PlanarTests
public import ExactHubbard.MixedScale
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

def selected {p p₁ l l₁ : ℕ} (τ : ℝ) (Z : Region .d2 L) :
    TwoSizeOutcome L p p₁ l l₁ → Region .d2 L
  | .small P ω => mask τ P Z ω
  | .large P ω => mask τ P Z ω

def pairAt {p p₁ l l₁ : ℕ} [NeZero p] [NeZero p₁] (τ : ℝ) (Z : Region .d2 L)
    (f : CWave .d2 L) : TwoSizeOutcome L p p₁ l l₁ → WeakExchange.Pair .d2 L
  | .small P ω => partTruncPair P (mask τ P Z ω) f ω
  | .large P ω => partTruncPair P (mask τ P Z ω) f ω

def twoPrice (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (R μ δ τ : ℝ) (Z Ur : Region .d2 L) (f : CWave .d2 L) (I : Region .d2 L) :=
  noReadLabelMean2DC p p₁ l l₁ f (fun o =>
    reducedPrice W R μ δ Iᶜ (Absorb.psiHot q Ur) (Absorb.psiHot_mem_Icc q Ur)
      (pairAt τ Z f o))

def twoVolume (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁] (R τ : ℝ)
    (Z : Region .d2 L) (f : CWave .d2 L) (I : Region .d2 L) :=
  noReadLabelMean2DC p p₁ l l₁ f (fun o =>
    exchangeDensity 2 * (((selected τ Z o) ∩ Iᶜ).card : ℝ) / R ^ 2)

def reductionCost (δ s : ℝ) :=
  (2*step1ExConst2D + 1 + 3*(2+(kappaConst .d2+1))) * δ * s^2 +
    2 * ((1800/2 + 2 * 1800^2 + 4 * 4^2) + 901) + 352 + step1ExConst2D

def HeatSupport (π : WeakExchange.Law (Region .d2 L)) (W : Window)
    (q : ℕ) (Ur S : Region .d2 L) : Prop :=
  ∀ x, x ∉ S → (∀ y, (torusGraph 2 L).Adj x y →
    Outside.extProfile π y = Outside.extProfile π x ∧
    Absorb.psiHot q Ur y = Absorb.psiHot q Ur x ∧
    Absorb.psiTildeHot q Ur y = Absorb.psiTildeHot q Ur x) ∧
    (∀ a : Fin 2, ∀ t : ℕ, t < W.stop →
      Outside.extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d2 L)) = Outside.extProfile π x ∧
      Outside.extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d2 L)) = Outside.extProfile π x)

end PlanarCost

end ExactHubbard.Coherent
