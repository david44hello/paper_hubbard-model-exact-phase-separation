-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.JointRead
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadOutside2D SquareTJ.Leaf2D
open HubbardCoexistence.Phys HubbardSurface HubbardDoping.Spin HubbardDoping.Body MeasureTheory
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure

namespace Planar

variable {L p l n : ℕ} [NeZero L] [NeZero p] {R w : ℝ}

/-- Each spin-label measurement acts on the physical wave alone. The
conditional Pauli matrix uses the sum over the entire auxiliary space. -/
def pairMean (P : PartDraw .d2 L p l) (f : Fin n → ComplexWave .d2 L)
    (ω : CellIndex .d2 p → Label (Sites .d2 L)) : Pair .d2 L :=
  pauliPair (stdSign _) Finset.univ (partLabelSpinor P ω) (partLabelSpinor_unit P ω)
    (fun i => partLabelAmp P (f i) ω)

def labelMean (p l : ℕ) [NeZero p] (f : Fin n → ComplexWave .d2 L)
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → Pair .d2 L → ℝ) : ℝ :=
  (uniformLaw (PartDraw .d2 L p l)).mean fun P =>
    ∫ ω, (∑ i, partSpinLabelWeight P (f i) ω) * F P ω (pairMean P f ω)
      ∂(allMeasure (Sites .d2 L) (CellIndex .d2 p))

def measured (p l : ℕ) [NeZero p] (K : Cells .d2 L R w)
    (τ η : ℝ) (f : Fin n → ComplexWave .d2 L) (Y : Region .d2 L) (empty : Bool) : ℝ :=
  labelMean p l f fun P ω Γ =>
    let Ω := partNoReadRegion τ P Finset.univ ω
    if empty then Outside.untruncEmptyVolume K (2*η) Ω Γ Y
    else Outside.untruncBadCharge K (2*η) Ω Γ Y

def excess (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (f : Fin n → ComplexWave .d2 L) (Q : Sites .d2 L) : ℝ :=
  max 0 ((∑ i, Outside.weightedKinetic .d2 R (chiHatQ q Q) (f i)) -
    labelMean p l f fun _ _ Γ =>
      (Absorb.scalePair Γ (chiHatQ q Q) (chiHatQ_mem_Icc q Q)).qbar W R Finset.univ)

def gamma (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (τ η C₂ : ℝ) (f : Fin n → ComplexWave .d2 L)
    (Q : Sites .d2 L) : ℝ :=
  measured p l K τ η f (enlarged .d2 L q Q) false +
    max 0 ((∑ i, cubeKineticC R q (f i) Q) - C₂ * ((q:ℝ)/R)^2) +
    excess p₁ l₁ q W R f Q

def ref (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Fin n → ComplexWave .d2 L) (empty : Bool) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    measured p l K τ η (fun i => translateWaveC a (f i)) (cube q 0) empty / ((q:ℝ)/R)^2

def refExcess (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (f : Fin n → ComplexWave .d2 L) : ℝ :=
  (Outside.unifSiteLaw .d2 L).mean fun a =>
    excess p l q W R (fun i => translateWaveC a (f i)) 0 / ((q:ℝ)/R)^2

end Planar

end FixedU
