-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Tree
public import WeakExchange.LeafLaw
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

def domain (d : Dim) (U : ℝ) : Set ℝ :=
  Set.Icc (-(polaronR d U ^ d.toNat)) (polaronR d U ^ d.toNat)

def lower (d : Dim) (b : ℝ) := b * rhoStarConst d
def upper (d : Dim) (b : ℝ) := (1-8*b) * rhoStarConst d

def supportLine (D : Set ℝ) (E : ℝ → ℝ) (x m : ℝ) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, E x + m * (y-x) ≤ E y

/-- The two support slopes are chosen separately, at the indicated
densities of the same thermodynamic energy. -/
structure Contacts (Z : Interaction d) (U b : ℝ) where
  a₀ : ℝ
  E : ℝ → ℝ
  m : ℝ
  m' : ℝ
  limit : Z.Limit U a₀ E
  convex : ConvexOn ℝ (domain d U) E
  left : supportLine (domain d U) E (lower d b) m'
  right : supportLine (domain d U) E (upper d b) m

namespace Contacts
variable {Z : Interaction d} {U b : ℝ} (H : Contacts Z U b)
def p := H.m * upper d b - H.E (upper d b)
def slopeCost := (H.m - H.m') * lower d b / 2
end Contacts

def interface (d : Dim) (b s c : ℝ) := c * b ^ ((d.toReal - 1)/d.toReal) * s ^ (d.toNat-1)

namespace Layout
variable (G : Layout d L) {Z : Interaction d} {U b : ℝ}

def onLeaf (U b c₅ : ℝ) (s : G.Record) (ψ : Vec d L) : Prop :=
  ∀ X, G.amplitude U b c₅ s X = 0 → ψ X = 0

/-- Homogeneous form of the normalized leaf inequality, including the zero
component in a decomposition. δ bounds the error per unit volume. -/
def LeafBound (H : Contacts Z U b) (ε c c₅ δ : ℝ) : Prop :=
  ∀ s ∈ G.leaves, ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) 1) →
    ∀ ψ : Vec d L, G.onLeaf U b c₅ s ψ →
    (-H.p * volume d U L + H.slopeCost * G.lowVolume U s -
      cost (d := d) U ε κ Finset.univ - δ * volume d U L) * ‖ψ‖^2 +
      interface d b (G.scale U 0) c * G.payment U s ψ ≤
        grand Z U H.a₀ H.m Finset.univ κ ψ

def expectedLow (U b c₅ : ℝ) (ψ : Vec d L) : ℝ :=
  ∑ s ∈ G.leaves, G.lowVolume U s * ‖G.localized U b c₅ s ψ‖^2

def expectedPay (U b c₅ : ℝ) (ψ : Vec d L) : ℝ :=
  ∑ s ∈ G.leaves, G.payment U s (G.localized U b c₅ s ψ)

def AllBound (H : Contacts Z U b) (c c₅ a δ : ℝ) : Prop :=
  ∀ ψ : Vec d L, ‖ψ‖ = 1 →
    H.slopeCost * G.expectedLow U b c₅ ψ +
      (interface d b (G.scale U 0) c / 2) * G.expectedPay U b c₅ ψ ≤
    grand Z U H.a₀ H.m Finset.univ 0 ψ + H.p * volume d U L +
      (2*a + δ) * volume d U L

def Suitable (U S ρ : ℝ) (M k : ℕ) : Prop :=
  G.M = M ∧ G.k = k ∧ G.scale U 0 ∈ Set.Icc S (S+1) ∧ G.growth U ∧
  CorrectPeriod (polaronR d U) ρ G.q ∧ (k ≠ 0 → M+2 ≤ G.mult 1)

end Layout

/-- k and the error tolerance are chosen before the lower bound on L.
The side after rounding may lie anywhere in [S,S+1]. -/
def LeafLaw (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ ρ ∈ Set.Ioc (0:ℝ) (1/2),
  ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, Z.Bounds U C₀ ε → ∀ H : Contacts Z U b,
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ G : Layout d L, G.Suitable U S ρ M k → G.LeafBound H ε c c₅ δ

def AllLaw (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ c₅ ∈ Set.Ioc (0:ℝ) 1,
  ∃ ρ ∈ Set.Ioc (0:ℝ) (1/2), ∃ a : ℝ → ℕ → ℝ → ℝ, ∀ᶠ S : ℝ in atTop,
    (∀ s ∈ Set.Icc S (S+1), Fast s (a s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, Z.Bounds U C₀ ε → ∀ H : Contacts Z U b,
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ G : Layout d L, G.Suitable U S ρ M k →
      G.AllBound H c c₅ (a (G.scale U 0) k (G.scale U k)) δ

/-- The limiting function is obtained from the charge-sector minima for
this interaction, with no tolerance on the line segment itself. -/
def EffectiveAffinity (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/16),
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, Z.Bounds U C₀ ε →
    ∃ a₀ E, Z.Limit U a₀ E ∧ Straight E (lower d b) (upper d b)

end ExactHubbard
