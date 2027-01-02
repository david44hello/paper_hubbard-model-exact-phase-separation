-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CWave
public import FixedU.ComplexOccupancy
public import WeakExchange.LabelBounds
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb
open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface

variable {d : Dim} {L q : ℕ} [NeZero L]

def fiveEnergy (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (q : ℕ)
    (f : CWave d L) (a : Sites d L) := R ^ 2 * kinetic d (fiveCube d L q a) f

/-- SpinLabelLaw of [J], with complex amplitudes. -/
structure ComplexSpinLaw {ι_σ : Type} [Fintype ι_σ]
    (D : Grid d L q) {R w : ℝ} (K : ι_σ → Cells d L R w)
    (J b η C₂ C_β δ_out δ_β : ℝ) (M : ℕ)
    (u : Sites d L → Kind) (f : CWave d L) (β : Sites d L → ℝ)
    (π_σ : Law ι_σ) (p_raw p_trunc : ι_σ → Pair d L) : Prop where
  beta_nonneg : ∀ a, 0 ≤ β a
  raw_fits : ∀ σ, 0 < π_σ.weight σ → ∀ a ∈ corners d L q,
    RawFitsKind D R b (u a) (p_raw σ) a
  mean_occ_le : ∀ a ∈ corners d L q,
    ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤ π_σ.mean (fun σ => cubeOcc (p_raw σ) D R a)
  trunc_le_raw : ∀ σ, 0 < π_σ.weight σ → ∀ a ∈ corners d L q,
    cubeOcc (p_trunc σ) D R a ≤ cubeOcc (p_raw σ) D R a ∧
    weightedTrace (p_raw σ) (fun x => D.χ a x ^ 2) -
      weightedTrace (p_trunc σ) (fun x => D.χ a x ^ 2) =
      rhoStarConst d * ((q : ℝ) / R) ^ d.toNat *
        (cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a)
  outside_le : ∀ a ∈ active d L q M u,
    fiveEnergy d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f →
    π_σ.mean (fun σ => cubeOcc (p_raw σ) D R a - cubeOcc (p_trunc σ) D R a) ≤ δ_out
  beta_le : ∀ a ∈ collar d L q M u,
    fiveEnergy d R q f a ≤ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f →
    β a ≤ C_β * π_σ.mean (fun σ => (K σ).badCharge η (p_trunc σ) (enlarged d L q a)) + δ_β


end WeakExchange.Absorb
