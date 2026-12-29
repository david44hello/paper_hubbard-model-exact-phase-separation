-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Period
public import ExactHubbard.Nesting
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface HubbardCoexistence.Phys

namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- Section 4 fixes the product cutoffs in [J]. In the single-cube
case the partition is constant. -/
def Canonical : Prop :=
  2 * G.q ≤ L → G.grid.χ = gridCutoff d L G.q

theorem cutoff_eq (hc : G.Canonical) (hq : 2 * G.q ≤ L)
    {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) (x : V d L) :
    G.χsq i a x = blockCutoff d L G.q (G.sideAt i) a x ^ 2 := by
  rw [χsq,G.corners_eq hi ha,hc hq]
  exact (blockCutoff_sq_eq_sum hq (dvd_mul_left G.q (G.mult i)) (G.level_fits hi) ha x).symm

end Layout

def CutoffPrice (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/8),
    ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ Z : Interaction d, ∀ ε ∈ Set.Icc (0:ℝ) 1,
    ∀ L : ℕ, ∀ [NeZero L], Even L → Z.BoundsAt U C₀ ε L →
    ∀ G : Layout d L, G.Canonical → G.scale U 0 ∈ Set.Icc S (S+1) → G.growth U → G.nodeBound Z U b c₅ C

def CutoffChain (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₀,
  ∃ a : ℝ → ℝ → ℕ → ℝ → ℝ,
  ∀ M : ℕ, 20 ≤ M → ∀ c₄ : ℝ, 0 < c₄ → ∃ c : ℝ, 0 < c ∧
  ∀ c₅ ∈ Set.Ioc (0:ℝ) c, ∀ᶠ S : ℝ in atTop,
  (∀ s ∈ Set.Icc S (S+1), Fast s (a c₅ s)) ∧
  ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ Z : Interaction d,
    ∀ L : ℕ, ∀ [NeZero L], Even L → Z.BoundsAt U C₀ ε L →
    ∀ G : Layout d L, G.Canonical → G.M = M → G.scale U 0 ∈ Set.Icc S (S+1) → G.growth U →
    ∀ a₀ m : ℝ, G.Chain Z U a₀ m ε b c₄ c₅ (a c₅ (G.scale U 0) G.k (G.scale U G.k))

def CutoffLeaf (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ ρ ∈ Set.Ioc (0:ℝ) (1/2),
  ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop,
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, Z.Bounds U C₀ ε → ∀ H : Contacts Z U b,
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ G : Layout d L, G.Canonical → G.Suitable U S ρ M k → G.LeafBound H ε c c₅ δ

def CutoffAll (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ c₅ ∈ Set.Ioc (0:ℝ) 1,
  ∃ ρ ∈ Set.Ioc (0:ℝ) (1/2), ∃ a : ℝ → ℕ → ℝ → ℝ, ∀ᶠ S : ℝ in atTop,
    (∀ s ∈ Set.Icc S (S+1), Fast s (a s)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, Z.Bounds U C₀ ε → ∀ H : Contacts Z U b,
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ G : Layout d L, G.Canonical → G.Suitable U S ρ M k →
      G.AllBound H c c₅ (a (G.scale U 0) k (G.scale U k)) δ


def cutoff_5_2 := ∀ d : Dim, CutoffPrice d
def cutoff_5_3 := ∀ d : Dim, CutoffChain d
def cutoff_8_1 := ∀ d : Dim, CutoffLeaf d
def cutoff_9_1 := ∀ d : Dim, CutoffAll d

end ExactHubbard
