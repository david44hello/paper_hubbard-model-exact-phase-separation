-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
public import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace

/-- A finite number-conserving local CAR polynomial, on a shape in the
infinite lattice. Products of bilinears span the charge-neutral algebra. -/
abbrev Offset (d : Dim) := Fin d.toNat → ℤ
abbrev Orbital (d : Dim) (S : Finset (Offset d)) := ↥S × Fin 2
abbrev PolynomialOn (d : Dim) (S : Finset (Offset d)) :=
  List (ℂ × List (Orbital d S × Orbital d S))

def place {d : Dim} {L : ℕ} [NeZero L] (x : V d L) (a : Offset d) : V d L :=
  fun j => x j + (a j : ZMod L)

def realize {d : Dim} {L : ℕ} [NeZero L] {S : Finset (Offset d)}
    (x : V d L) (P : PolynomialOn d S) : Op d L :=
  let orb := fun i : Orbital d S => (place (d := d) x i.1.val, i.2)
  (P.map fun term => term.1 •
    (term.2.map fun ij => create (orb ij.1) * annihilate (orb ij.2)).prod).sum

/-- Each translate of a shape contributes to the term with exactly that
support. Different words with the same support are added before taking norms. -/
structure Shape (d : Dim) where
  sites : Finset (Offset d)
  words : PolynomialOn d sites

abbrev Recipe (d : Dim) := List (Shape d)

def localTerm {d : Dim} {L : ℕ} [NeZero L] (P : Recipe d) (S : SetOfSites d L) : Op d L :=
  (P.map fun sh => ∑ x : V d L,
    if sh.sites.image (place (d := d) x) = S then realize (d := d) x sh.words else 0).sum

def compress {d : Dim} {L : ℕ} [NeZero L] (A : Op d L) : Op d L :=
  projectionOp (V d L) * A * projectionOp (V d L)

def onorm {d : Dim} {L : ℕ} [NeZero L] (A : Op d L) : ℝ :=
  ‖LinearMap.toContinuousLinearMap A‖

structure Perturbation (d : Dim) where
  range : ℕ
  short : Recipe d
  tail : Recipe d

namespace Perturbation
variable {d : Dim} {L : ℕ} [NeZero L]

def first (Z : Perturbation d) (S : SetOfSites d L) : Op d L :=
  compress (d := d) (localTerm Z.short S)

def rest (Z : Perturbation d) (S : SetOfSites d L) : Op d L :=
  compress (d := d) (localTerm Z.tail S)

def term (Z : Perturbation d) (S : SetOfSites d L) := Z.first S + Z.rest S

def total (Z : Perturbation d) (L : ℕ) [NeZero L] : Op d L :=
  ∑ S : SetOfSites d L, Z.term S

def Supported (r : ℕ) (S : SetOfSites d L) : Prop :=
  S.card ≤ r ∧ ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected

def noVacancy (S : SetOfSites d L) (ψ : Vec d L) : Prop :=
  ∀ X : Finset (V d L × Fin 2), ψ X ≠ 0 → ∀ x ∈ S, ∃ σ, (x, σ) ∈ X

/-- Conditions (Z1) through (Z3). Shapes use at most r sites and have
coordinate diameter at most r, where r ≤ √R. On each even torus of side
at least four and larger than 2r, the compressed terms are symmetric and
have connected support. The short term acts on at most three sites, costs
at most C₀J and vanishes without local vacancies. The fourth moment per
site of the other terms is at most εJ. -/
def Admissible (Z : Perturbation d) (J C₀ ε : ℝ) : Prop :=
  (Z.range : ℝ) ≤ Real.sqrt (polaronR d (4 / J)) ∧
  (∀ sh ∈ Z.short ++ Z.tail, sh.sites.card ≤ Z.range ∧
    ∀ a ∈ sh.sites, ∀ b ∈ sh.sites, ∀ j, |a j - b j| ≤ (Z.range : ℤ)) ∧
  ∀ L : ℕ, ∀ [NeZero L], 2 * Z.range < L → IsEvenTorusSize L →
    (∀ S : SetOfSites d L, (Z.first S).IsSymmetric ∧ (Z.rest S).IsSymmetric ∧
      (Z.first S ≠ 0 → Supported (d := d) (min 3 Z.range) S) ∧
      (Z.rest S ≠ 0 → Supported (d := d) Z.range S) ∧
      onorm (d := d) (Z.first S) ≤ C₀ * J ∧
      (∀ ψ : Vec d L, ψ ∈ projectedSpace (V d L) → noVacancy (d := d) S ψ →
        Z.first S ψ = 0)) ∧
    ∀ x : V d L, (∑ S : SetOfSites d L,
      if x ∈ S then (S.card : ℝ)^4 * onorm (d := d) (Z.rest S) else 0) ≤ ε * J

def ham (Z : Perturbation d) (J : ℝ) (L : ℕ) [NeZero L] : Op d L :=
  tJOp (torusGraph d.toNat L) J + Z.total L

def F (Z : Perturbation d) (J : ℝ) (L h : ℕ) [NeZero L] : ℝ :=
  groundEnergy (Z.ham J L) (sectorP d L h)

def excess (Z : Perturbation d) (J : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    excessY d (Z.F J L h) (Z.F J L 0) h / (torusSites d L : ℝ)

def zero (d : Dim) : Perturbation d := ⟨0, [], []⟩

theorem zero_admissible (d : Dim) {J C₀ ε : ℝ} (hJ : 0 < J) (hc : 0 ≤ C₀)
    (he : 0 ≤ ε) : (zero d).Admissible J C₀ ε := by
  have hsymm (L : ℕ) [NeZero L] : (0 : Op d L).IsSymmetric := by
    intro x y
    simp
  simp [Admissible, zero, first, rest, localTerm, compress, onorm, hsymm,
    mul_nonneg hc hJ.le, mul_nonneg he hJ.le, Real.sqrt_nonneg]

end Perturbation

/-- Theorem 1.4. Choose both thresholds before the potential, then one
slope for the whole interval, in unscaled units. -/
def StableLaw (d : Dim) : Prop :=
  ∀ ν C₀ : ℝ, 0 < ν → ν < 1 → 0 ≤ C₀ →
    ∃ j ε : ℝ, 0 < j ∧ 0 < ε ∧ ∀ J : ℝ, 0 < J → J ≤ j →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
      ∃ (e : ℝ → ℝ) (m : ℝ), HasLimit d (Z.excess J) e ∧
        ∀ δ ∈ Set.Icc (0 : ℝ) (cutoff d J ν), e δ = m * δ

end FixedU
