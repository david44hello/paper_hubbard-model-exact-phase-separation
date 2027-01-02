-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Labels
public import WeakExchange.Tree
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
variable {d : Dim} {L : ℕ} [NeZero L]

def occupancy (X : Occupation d L) (x : V d L) : ℕ :=
  (Finset.univ.filter fun σ : Fin 2 => (x,σ) ∈ X).card

def compatible (X Y : Occupation d L) (S : SetOfSites d L) : Prop :=
  (∀ x ∉ S, occupancy (d := d) X x = occupancy (d := d) Y x) ∧
    missing (d := d) S X = missing (d := d) S Y

def Osc (β : Occupation d L → ℝ) (X : Occupation d L) (S : SetOfSites d L) : ℝ :=
  sSup {r | ∃ Y Z : Occupation d L, compatible (d := d) X Y S ∧
    compatible (d := d) X Z S ∧ r = |β Y - β Z|}

/-- A single orientation from a defect toward a singly occupied neighbor.
The choice of spin of the representative has no effect for charge labels. -/
def exchanged (X : Occupation d L) (x y : V d L) : Occupation d L :=
  X.map (Equiv.prodCongr (Equiv.swap x y) (Equiv.refl (Fin 2))).toEmbedding

def price (Z : Interaction d) (U : ℝ) (β : Occupation d L → ℝ) (X : Occupation d L) : ℝ :=
  polaronR d U ^ 2 * ((1/2:ℝ) *
    (∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y ∧
        occupancy (d := d) X x ≠ 1 ∧ occupancy (d := d) X y = 1 then
      (β X - β (exchanged (d := d) X x y))^2 else 0) +
    2 * ∑ S, onorm (d := d) (Z.term L S) * Osc (d := d) β X S ^ 2)

def weighted (θ : Occupation d L → ℝ) (ψ : Vec d L) : Vec d L :=
  WithLp.toLp 2 fun X => (θ X : ℂ) * ψ X

def Blind (T : LabelTree (Occupation d L)) : Prop :=
  match T with
  | .leaf => True
  | .fork β left right =>
    (∀ X Y, (∀ x, occupancy (d := d) X x = occupancy (d := d) Y x) → β X = β Y) ∧
    Blind left ∧ Blind right

def TreeBound (Z : Interaction d) (U a₀ μ : ℝ) (ψ : Vec d L)
    (T : LabelTree (Occupation d L)) : Prop :=
  T.leaves (fun θ => grand Z U a₀ μ Finset.univ 0 (weighted (d := d) θ ψ)) (fun _ => 1) -
    T.nodes (fun β θ => ∑ X, ‖weighted (d := d) θ ψ X‖^2 * price Z U β X) (fun _ => 1) ≤
      grand Z U a₀ μ Finset.univ 0 ψ

def TreeLaw (d : Dim) : Prop :=
  ∀ U : ℝ, 4 ≤ U → ∀ Z : Interaction d, ∀ L : ℕ, ∀ [NeZero L], Even L →
    GoodTerms (Z.term L) → ∀ a₀ μ : ℝ, ∀ ψ : Vec d L, ∀ T : LabelTree (Occupation d L),
    Blind (d := d) T → TreeBound Z U a₀ μ ψ T

namespace Layout
variable (G : Layout d L)

def growth (U : ℝ) : Prop :=
  ∀ i < G.k, G.scale U i ^ 10 ≤ G.scale U (i+1) ∧ G.scale U (i+1) ≤ G.scale U i ^ 100

def steep (U b c₅ : ℝ) (i : ℕ) :=
  Real.sqrt (c₅ * (1/2:ℝ)^(i+1) * gap b i * G.scale U i ^ (2*d.toNat-1) * G.scale U 0 ^ 2)

def noise (U b c₅ : ℝ) (i : ℕ) :=
  Real.pi/2 * Real.exp (-G.steep U b c₅ i * gap b i / 12)

def angle (U b c₅ : ℝ) (i : ℕ) (low : Bool) (v : ℝ) :=
  let r := if low then |v| - mid b i / 6 else max (1 - mid b i - v) (v - 2 - mid b i)
  let h := gap b i / 12
  let ε := G.noise U b c₅ i
  if r ≤ h then ε * (max 0 r / h) else min (Real.pi/2) (ε * Real.exp (G.steep U b c₅ i * (r-h)))

def readWeight (U b c₅ : ℝ) (i : ℕ) (m : Mark) (v : ℝ) : ℝ :=
  let f := G.angle U b c₅ i false v
  let e := G.angle U b c₅ i true v
  let n := Real.sin f * Real.sin e
  match m with
  | .none => 1
  | .full => Real.cos f
  | .low => Real.sin f * Real.cos e
  | .neither => n
  | .thin => if 0 ≤ v ∧ v < 3/2 then n else 0
  | .high => if 3/2 ≤ v then n else 0
  | .negative => if v < 0 then n else 0

def amplitude (U b c₅ : ℝ) (s : G.Record) (X : Occupation d L) :=
  ∏ i : Fin (G.k+1), ∏ a ∈ G.centers i, G.readWeight U b c₅ i (s i a) (G.u U X i a)

def localized (U b c₅ : ℝ) (s : G.Record) (ψ : Vec d L) :=
  weighted (d := d) (G.amplitude U b c₅ s) ψ

def nodeBound (Z : Interaction d) (U b c₅ C : ℝ) : Prop :=
  ∀ i ≤ G.k, ∀ a ∈ G.centers i, ∀ low : Bool, ∀ X : Occupation d L,
    let β := fun Y => G.angle U b c₅ i low (G.u U Y i a)
    let w := if low = true ∨ 1/4 ≤ G.u U X i a then Real.sin (β X) ^ 2 else 0
    price Z U β X ≤ C / G.scale U 0 ^ 2 / G.scale U i ^ (2*d.toNat) *
      G.steep U b c₅ i ^ 2 * (w + G.noise U b c₅ i ^ 2) *
      (G.scale U i ^ d.toNat + ((doublons (d := d) X ∩ G.support i a).card : ℝ))

def payment (U : ℝ) (s : G.Record) (ψ : Vec d L) :=
  ∑ X, ‖ψ X‖^2 * G.pay U s X (G.centers 0)

def lowVolume (U : ℝ) (s : G.Record) :=
  G.scale U 0 ^ d.toNat * ((G.centers 0).filter fun x => G.kind s x = .void).card

def Chain (Z : Interaction d) (U a₀ m ε b c₄ c₅ a : ℝ) : Prop :=
  ∃ κ : G.Record → V d L → ℝ, (∀ s ∈ G.leaves, ∀ x, κ s x ∈ Set.Icc (0:ℝ) 1) ∧
    (∀ s ∈ G.leaves, ∀ X, G.amplitude U b c₅ s X ≠ 0 →
      cost (d := d) U ε (κ s) Finset.univ ≤
        c₄ * G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.centers 0) + a * volume d U L) ∧
    ∀ ψ : Vec d L,
      (∑ s ∈ G.leaves, let f := G.localized U b c₅ s ψ
        grand Z U a₀ m Finset.univ (κ s) f -
          c₄ * G.scale U 0 ^ (d.toNat-1) * G.payment U s f) -
          a * volume d U L * ‖ψ‖^2 ≤ grand Z U a₀ m Finset.univ 0 ψ

end Layout

def PriceLaw (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Set.Ioc (0:ℝ) (1/8),
    ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop,
    ∀ Z : Interaction d, ∀ ε ∈ Set.Icc (0:ℝ) 1,
    ∀ L : ℕ, ∀ [NeZero L], Even L → Z.BoundsAt U C₀ ε L →
    ∀ G : Layout d L, G.scale U 0 ∈ Set.Icc S (S+1) → G.growth U → G.nodeBound Z U b c₅ C

/-- Uniform decay over the side lengths allowed by the growth rule. -/
def Fast (s : ℝ) (a : ℕ → ℝ → ℝ) : Prop :=
  (∀ i ℓ, s^(10^i : ℕ) ≤ ℓ → 0 ≤ a i ℓ) ∧
  ∀ n : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ i : ℕ in atTop, ∀ ℓ ≥ s^(10^i : ℕ), a i ℓ * ℓ^n ≤ δ

def ChainLaw (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₀,
  ∃ a : ℝ → ℝ → ℕ → ℝ → ℝ,
  ∀ M : ℕ, 20 ≤ M → ∀ c₄ : ℝ, 0 < c₄ → ∃ c : ℝ, 0 < c ∧
  ∀ c₅ ∈ Set.Ioc (0:ℝ) c, ∀ᶠ S : ℝ in atTop,
  (∀ s ∈ Set.Icc S (S+1), Fast s (a c₅ s)) ∧
  ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ Z : Interaction d,
    ∀ L : ℕ, ∀ [NeZero L], Even L → Z.BoundsAt U C₀ ε L →
    ∀ G : Layout d L, G.M = M → G.scale U 0 ∈ Set.Icc S (S+1) → G.growth U →
    ∀ a₀ m : ℝ, G.Chain Z U a₀ m ε b c₄ c₅ (a c₅ (G.scale U 0) G.k (G.scale U G.k))

end ExactHubbard
