-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.NormCut
public import FixedU.SpatialTransfer
public import FixedU.ThermoH
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open FixedU.BeforeCut

/-- A line with a free intercept on the full closed interval. -/
def Straight (e : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ m p : ℝ, ∀ x ∈ Set.Icc a b, e x = m * x - p

/-- Critical density in units of holes per lattice site. -/
def critical (d : Dim) (U : ℝ) : ℝ := rhoStarConst d * polaronR d U ^ (-d.toReal)

def Band (d : Dim) (U ν : ℝ) : Set ℝ :=
  Set.Icc (ν * critical d U) ((1 - ν) * critical d U)

def Affinity (d : Dim) (U ν : ℝ) (e : ℝ → ℝ) : Prop :=
  Straight e (ν * critical d U) ((1 - ν) * critical d U)

/-- Every affine interval in the density domain through the midpoint is
contained in this one. Both of its endpoints are included. -/
def Largest (e : ℝ → ℝ) (x a b : ℝ) : Prop :=
  0 ≤ a ∧ a ≤ x ∧ x ≤ b ∧ b ≤ 1 ∧ Straight e a b ∧
    ∀ l r : ℝ, 0 ≤ l → l ≤ x → x ≤ r → r ≤ 1 → Straight e l r → a ≤ l ∧ r ≤ b

def ExactLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1/2 → ∀ᶠ U : ℝ in atTop,
    HasLimit d (hubExcess d U) (hubEnergy d U) ∧ Affinity d U ν (hubEnergy d U)

def EndsLaw (d : Dim) : Prop :=
  ∃ a b : ℝ → ℝ,
    (∀ᶠ U : ℝ in atTop, HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      Largest (hubEnergy d U) (critical d U / 2) (a U) (b U)) ∧
    Tendsto (fun U => polaronR d U ^ d.toReal * a U) atTop (𝓝 0) ∧
    Tendsto (fun U => polaronR d U ^ d.toReal * b U) atTop (𝓝 (rhoStarConst d))

/-- One side length before the torus, charge sector and state. The common
translation may depend on the state. We allow any nonempty disjoint family
covering the specified volume, which includes the regular grids. -/
def Separated (d : Dim) (U ν ε t : ℝ) : Prop :=
  ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧ ℓ * polaronR d U = q ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
    ∀ h ≤ torusSites d L, holeDensity d L h ∈ Band d U ν →
    ∀ ρ : Op d L, IsHubbardGround d L U h ρ →
    ∀ O : SetOfSites d L, Division (d := d) ε q O →
      ∃ z : V d L, fraction (d := d) ρ ν ν ℓ q O z ≤ ε

/-- The repulsion threshold is independent of the tolerance. The lower
length threshold is uniform in the repulsion. There is no upper cutoff. -/
def SpatialLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1/2 → ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ U ≥ U₀, ∀ t ≥ t₀, Separated d U ν ε t

/-- Each term is the translation sum of the specified local, charge-neutral
fermion polynomials with that exact support. The same list is used at every size. -/
def terms {d : Dim} (W : Probe d) (L : ℕ) [NeZero L] : Family d L :=
  fun S => localTerm (W.recipe S.card) S

def Allowed {d : Dim} (W : Probe d) (r₀ : ℕ) (η : ℝ) : Prop :=
  W.range ≤ r₀ ∧ ∀ L : ℕ, ∀ [NeZero L], IsEvenTorusSize L → 2*r₀ < L →
    Local (terms W L) ∧ Hermitian (terms W L) ∧ Covariant (terms W L) ∧
      ∀ x : V d L, (∑ S : SetOfSites d L,
        if x ∈ S then onorm (d := d) (terms W L S) else 0) ≤ η

/-- Sector minimum on the full electron Fock space, including double occupancy. -/
def perturbedE {d : Dim} (W : Probe d) (U : ℝ) (L h : ℕ) [NeZero L] : ℝ :=
  groundEnergy (hubbardModelOp (torusGraph d.toNat L) U + total (terms W L)) (sectorH d L h)

def perturbedExcess {d : Dim} (W : Probe d) (U : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    (perturbedE W U L h - perturbedE W U L 0 + 2*d.toReal*h) / torusSites d L

def StabilityLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1/2 → ∀ r₀ : ℕ, 1 ≤ r₀ →
    ∃ U₀ ε : ℝ, 0 < U₀ ∧ 0 < ε ∧ ∀ U ≥ U₀, ∀ W : Probe d,
      Allowed W r₀ (ε / U) → ∃ e : ℝ → ℝ,
        HasLimit d (perturbedExcess W U) e ∧ Affinity d U ν e

end ExactHubbard
