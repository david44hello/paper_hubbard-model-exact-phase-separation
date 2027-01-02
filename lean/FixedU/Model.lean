-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.Rounding
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace

abbrev V (d : Dim) (L : ℕ) := Site d.toNat L
abbrev Vec (d : Dim) (L : ℕ) [NeZero L] := Fock (V d L × Fin 2)
abbrev Op (d : Dim) (L : ℕ) [NeZero L] := Module.End ℂ (Vec d L)
abbrev SetOfSites (d : Dim) (L : ℕ) := Finset (V d L)

def sectorH (d : Dim) (L h : ℕ) [NeZero L] :=
  electronSector (V d L × Fin 2) (torusSites d L - h)

def sectorP (d : Dim) (L h : ℕ) [NeZero L] :=
  projectedSpace (V d L) ⊓ sectorH d L h

/-- Centering adds Uh/2 to the energy in this sector. The subtraction in
torusX cancels exactly that term as well as the kinetic band edge. -/
def hubExcess (d : Dim) (U : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    torusX d L U h / (torusSites d L : ℝ)

/-- Convergence along every sequence of even torus sides at least four
tending to infinity, with physical hole counts and convergent density. -/
def HasLimit (d : Dim) (f : ℕ → ℕ → ℝ) (e : ℝ → ℝ) : Prop :=
  ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ L h : ℕ → ℕ,
    (∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n)) →
    Tendsto L atTop atTop →
    Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ) →
    Tendsto (fun n => f (L n) (h n)) atTop (𝓝 (e δ))

/-- Upper thermodynamic envelope on the canonical even tori. Statements
about the physical limit separately require convergence to this function. -/
def hubEnergy (d : Dim) (U δ : ℝ) : ℝ :=
  limsup (fun n => hubExcess d U (side n) (rounded d δ n)) atTop

def exponent (U : ℝ) := U ^ ((1 : ℝ) / 12)
def remainder (U : ℝ) := Real.exp (-3 * exponent U)
def tolerance (U : ℝ) := Real.exp (-exponent U)
def edge (d : Dim) (U ν : ℝ) := cutoff d (exchangeJ U) ν

/-- Theorem 1.1. A single slope works throughout the interval. -/
def EnergyLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ m : ℝ → ℝ,
    Tendsto (fun U => m U * polaronR d U ^ 2) atTop (𝓝 (kappaConst d)) ∧
    ∀ᶠ U : ℝ in atTop, HasLimit d (hubExcess d U) (hubEnergy d U) ∧
      ∀ δ ∈ Set.Icc (0 : ℝ) (edge d U ν),
        |hubEnergy d U δ - m U * δ| ≤ tolerance U

/-- Corollary 1.2. The obstruction will also be formulated for the upper
envelope, independently of the existence of the limit. -/
def EndpointLaw (d : Dim) : Prop :=
  ∀ c : ℝ, rhoStarConst d < c → ∃ b : ℝ, 0 < b ∧ ∀ᶠ U : ℝ in atTop,
    ∀ m : ℝ, ∃ δ ∈ Set.Icc (0 : ℝ) (c * polaronR d U ^ (-d.toReal)),
      b * exchangeJ U ≤ |hubEnergy d U δ - m * δ|

/-- Signed missing charge. A doubly occupied site contributes minus one. -/
def missing {d : Dim} {L : ℕ} [NeZero L] (B : SetOfSites d L)
    (X : Finset (V d L × Fin 2)) : ℝ :=
  (B.card : ℝ) - (X.filter fun p => p.1 ∈ B).card

def middle {d : Dim} {L : ℕ} [NeZero L] (ρ : Op d L)
    (ν ε ℓ : ℝ) (q : ℕ) (z : V d L) : ℝ :=
  let a := rhoStarConst d * ℓ ^ d.toNat
  ∑ X : Finset (V d L × Fin 2),
    if missing (d := d) (cube q z) X ∈ Set.Icc (ε * a) ((1 - ν) * a)
    then basisProb ρ X else 0

def fraction {d : Dim} {L : ℕ} [NeZero L] (ρ : Op d L)
    (ν ε ℓ : ℝ) (q : ℕ) (O : SetOfSites d L) (z : V d L) : ℝ :=
  (∑ x ∈ O, middle (d := d) ρ ν ε ℓ q (x + z)) / O.card

/-- A nonempty family of pairwise disjoint cubes covering at least
a fraction 1 - ε of the sites. -/
def Division {d : Dim} {L : ℕ} [NeZero L] (ε : ℝ) (q : ℕ) (O : SetOfSites d L) : Prop :=
  O.Nonempty ∧ (O : Set (V d L)).PairwiseDisjoint (cube q) ∧
  (1 - ε) * (torusSites d L : ℝ) ≤ (O.biUnion (cube q)).card

/-- Theorem 1.3. For ν and ε in (0,1), choose the cube side before the
large even torus and the ground state at any allowed hole count. A common
translation is allowed for each state and division. -/
def SpaceLaw (d : Dim) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → ν < 1 → 0 < ε → ε < 1 →
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ᶠ U : ℝ in atTop,
    ∀ t ∈ Set.Icc ℓ₀ (Real.exp (exponent U)),
    ∃ ℓ ∈ Set.Icc t (2 * t), ∃ q : ℕ, 0 < q ∧ ℓ * polaronR d U = q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
      ∀ h ≤ torusSites d L, (h : ℝ) ≤ edge d U ν * torusSites d L →
      ∀ ρ : Op d L, IsHubbardGround d L U h ρ →
      ∀ O : SetOfSites d L, Division (d := d) ε q O →
      ∃ z : V d L, fraction (d := d) ρ ν ε ℓ q O z ≤ ε

end FixedU
