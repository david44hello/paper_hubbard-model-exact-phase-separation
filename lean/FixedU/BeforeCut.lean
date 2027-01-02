-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PairRemoval
public import FixedU.Translate
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut

abbrev Family (d : Dim) (L : ℕ) [NeZero L] := SetOfSites d L → Op d L
abbrev Series (d : Dim) := ℕ → Recipe d
variable {d : Dim} {L : ℕ} [NeZero L]

/-- One translation-invariant potential on the infinite lattice, indexed by
the size of the support. Each size involves only finitely many shapes. -/
def Shapes (P : Series d) : Prop :=
  ∀ n, ∀ sh ∈ P n, sh.sites.card = n ∧
    ((ADHH.lattice d.toNat).induce (sh.sites : Set (Offset d))).Connected

def Agrees (P : Series d) (A : Family d L) : Prop :=
  ∀ S : SetOfSites d L, S.card < L → A S = localTerm (P S.card) S

def total (A : Family d L) : Op d L := ∑ S, A S

def weight (κ : ℝ) (A : Family d L) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : V d L =>
    ∑ S : SetOfSites d L, if x ∈ S then Real.exp (κ * S.card) * onorm (d := d) (A S) else 0

def Local (A : Family d L) : Prop :=
  ∀ S, (A S ≠ 0 → ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected) ∧
    OutsideCommute S (A S) ∧ Commute (A S) (localElectrons S)

def Hermitian (A : Family d L) : Prop := ∀ S, (A S).IsSymmetric

def Covariant (A : Family d L) : Prop :=
  ∀ (t : V d L) (u : Occupation d L → ℝ), Spin.shiftSigns (d := d) t u →
    ∀ S, Spin.Transports (Spin.shiftO (d := d) t) u (A S) (A (Spin.shiftS (d := d) t S))

def bracket (A B : Family d L) : Family d L := fun S =>
  ∑ T : SetOfSites d L, ∑ F : SetOfSites d L,
    if T ∪ F = S ∧ (T ∩ F).Nonempty then A T * B F - B F * A T else 0

/-- One copy of each unordered nearest-neighbor bond. -/
def hops (S : SetOfSites d L) : Op d L :=
  (((1 / 2 : ℝ) : ℂ)) • ∑ x ∈ S, ∑ y ∈ S,
    if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
      -∑ σ : Fin 2, (create (x,σ) * annihilate (y,σ) + create (y,σ) * annihilate (x,σ))
    else 0

def plus (S : SetOfSites d L) : Op d L :=
  ∑ j ∈ Finset.range S.card,
    localDoublonProj (d := d) S (j+1) * hops S * localDoublonProj (d := d) S j

def minus (S : SetOfSites d L) : Op d L := LinearMap.adjoint (plus S)

def first (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Family d L :=
  ((U⁻¹ : ℝ) : ℂ) • (plus - minus : Family d L)

def second (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Family d L :=
  vZeroTerm + ((U⁻¹ : ℝ) : ℂ) • bracket plus minus

def conjugate (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (A : Op d L) : Op d L :=
  Y.toLinearEquiv.toLinearMap * A * Y.symm.toLinearEquiv.toLinearMap

def unitaryProduct (A : ℕ → Family d L) : ℕ → Vec d L →L[ℂ] Vec d L
  | 0 => NormedSpace.exp (LinearMap.toContinuousLinearMap (total (A 0)))
  | n+1 => NormedSpace.exp (LinearMap.toContinuousLinearMap (total (A (n+1)))) * unitaryProduct A n

/-- The first factor is exp(S₁). Later factors are multiplied on the left.
All generators conserve the local electron number on every support. -/
def Generators (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (U c C : ℝ) (n : ℕ) : Prop :=
  ∃ (A : ℕ → Family d L) (κ : ℕ → ℝ), A 0 = first d L U ∧
    Y.toContinuousLinearEquiv.toContinuousLinearMap = unitaryProduct A n ∧
    ∀ j ≤ n, Local (A j) ∧ Covariant (A j) ∧
      (∀ S, LinearMap.adjoint (A j S) = -(A j S)) ∧
      c / Real.log (j+2) ≤ κ j ∧ weight (κ j) (A j) ≤ C / U * ((2:ℝ)/3)^j

/-- Equations (2.2) through (2.4) before discarding any interaction.
The conjugation estimate covers non-translation-invariant probes too. -/
structure Dressed (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (A B : Family d L)
    (U c C κ : ℝ) (n : ℕ) : Prop where
  generators : Generators Y U c C n
  conserves : ∀ k, ∀ ψ : Vec d L,
    Y ψ ∈ electronSector (V d L × Fin 2) k ↔ ψ ∈ electronSector (V d L × Fin 2) k
  translates : ∀ (t : V d L) (u : Occupation d L → ℝ), Spin.shiftSigns (d := d) t u →
    ∀ ψ, Y (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
      Spin.pull (Spin.shiftO (d := d) t) u (Y ψ)
  terms : Local A ∧ Local B ∧ Hermitian A ∧ Hermitian B ∧ Covariant A ∧ Covariant B
  diagonal : ∀ S, Commute (A S) (localDoublons S)
  offDiagonal : ∀ S, pinchDoublons S (B S) = 0
  rotation : conjugate Y (hubbardModelOp (torusGraph d.toNat L) U) =
    (U:ℂ) • D d L + total A + total B
  bounded : weight κ A ≤ C
  offSmall : weight κ B ≤ ((2:ℝ)/3)^n
  correction : weight κ (A - second d L U) ≤ C / U^2
  probes : ∀ W : Family d L, Local W → Hermitian W → ∃ X : Family d L,
    Local X ∧ Hermitian X ∧ total X = conjugate Y (total W) - total W ∧
      weight κ X ≤ C / U * weight 2 W

/-- A finite-range perturbation specified on the infinite lattice.
The number of sites, rather than the number of bonds, bounds its range. -/
structure Probe (d : Dim) where
  range : ℕ
  recipe : Series d
  shapes : Shapes recipe
  finite : ∀ n > range, recipe n = []

/-- Compatibility for translation-covariant perturbations. The output
series is selected on the infinite lattice. Its terms of size less than
L then agree on the torus, including in the conjugation identity for
the very same Y as in the unperturbed problem. -/
def Transforms (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (U C κ : ℝ)
    (correction : Probe d → Series d) : Prop :=
  ∀ T : Probe d, 2*T.range < L →
    ∀ W : Family d L, Agrees T.recipe W → (∀ S, T.range < S.card → W S = 0) →
      Local W → Hermitian W → Covariant W →
    ∃ X : Family d L, Agrees (correction T) X ∧ Local X ∧ Hermitian X ∧ Covariant X ∧
      total X = conjugate Y (total W) - total W ∧ weight κ X ≤ C / U * weight 2 W

/-- A target of the periodic CAR argument. In particular, the majorant,
depth, decay rate, both uncut recipes and the action on finite-range
probes are independent of the volume.
This is distinct from the input about finite spin systems. -/
def Law (d : Dim) : Prop :=
  ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < M₀ ∧ ∀ᶠ U : ℝ in atTop,
    let n := ADHH.steps U (54 * Real.pi * M₀)
    let κ := 1 / (1 + Real.log (n+1))
    1 ≤ n ∧ c * U / (Real.log U)^3 ≤ n ∧ c / Real.log U ≤ κ ∧
    ∃ P Q : Series d, Shapes P ∧ Shapes Q ∧
    ∃ correction : Probe d → Series d, (∀ T, Shapes (correction T)) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (A B : Family d L),
        Agrees P A ∧ Agrees Q B ∧ Dressed Y A B U c C κ n ∧ Transforms Y U C κ correction

end BeforeCut

end FixedU
