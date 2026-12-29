-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Model
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open FixedU.BeforeCut HubbardCoexistence.Phys

variable {d : Dim} {L : ℕ} [NeZero L]

/-- The two interactions are specified on the infinite lattice. -/
structure Interaction (d : Dim) where
  short : Series d
  tail : Series d

def restrict (P : Series d) (L : ℕ) [NeZero L] : Family d L :=
  fun S => if S.card < L then localTerm (P S.card) S else 0

def Interaction.term (Z : Interaction d) (L : ℕ) [NeZero L] : Family d L :=
  restrict Z.short L + restrict Z.tail L

def rate (d : Dim) (U : ℝ) := polaronR d U ^ (-(1:ℝ)/(8*d.toReal))

def GoodTerms (A : Family d L) : Prop := Local A ∧ Hermitian A ∧ Covariant A

def Interaction.BoundsAt (Z : Interaction d) (U C₀ ε : ℝ) (L : ℕ) [NeZero L] : Prop :=
    let A := restrict Z.short L
    let B := restrict Z.tail L
    GoodTerms A ∧ GoodTerms B ∧
    (∀ S, (3 < S.card → A S = 0) ∧ onorm (d := d) (A S) ≤ C₀ * exchangeJ U ∧
      Commute (A S) (localDoublons S) ∧
      ∀ ψ : Vec d L, localDoublons (d := d) S ψ = 0 →
        localVacancies (d := d) S ψ = 0 → A S ψ = 0) ∧
    ∀ x : V d L, (∑ S : SetOfSites d L, if x ∈ S then
      ((S.card:ℝ)^4 + Real.exp (rate d U * S.card)) * onorm (d := d) (B S)
      else 0) ≤ ε * exchangeJ U

def Interaction.Bounds (Z : Interaction d) (U C₀ ε : ℝ) : Prop :=
  Shapes Z.short ∧ Shapes Z.tail ∧
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → Z.BoundsAt U C₀ ε L

/-- Bond terms are summed over both orientations with a factor one half. -/
def Interaction.ham (Z : Interaction d) (U : ℝ) (L : ℕ) [NeZero L] : Op d L :=
  (U:ℂ) • D d L + total (Z.term L) + ((1:ℂ)/2) •
    ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then
      bondHopD (d := d) x y - (exchangeJ U : ℂ) • singletOp x y else 0

def chargeOp (A : SetOfSites d L) : Op d L := localVacancies A - localDoublons A

def smoothCharge (χ : V d L → ℝ) : Op d L :=
  ∑ x, (χ x : ℂ) • chargeOp (d := d) {x}

open scoped Classical in
def variationSet (χ : V d L → ℝ) :=
  Finset.univ.filter fun x => ∃ y, (torusGraph d.toNat L).Adj x y ∧ χ y ≠ χ x

def RotationControl (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (U C : ℝ) : Prop :=
  (∀ k, ∀ ψ : Vec d L, Y ψ ∈ electronSector (V d L × Fin 2) k ↔
    ψ ∈ electronSector (V d L × Fin 2) k) ∧
  (∀ (t : V d L) u, Spin.shiftSigns (d := d) t u →
    ∀ ψ, Y (Spin.pull (Spin.shiftO (d := d) t) u ψ) =
      Spin.pull (Spin.shiftO (d := d) t) u (Y ψ)) ∧
  ∀ (χ : V d L → ℝ) (Δ : ℝ), 0 ≤ Δ → (∀ x, χ x ∈ Set.Icc (0:ℝ) 1) →
    (∀ x y, (torusGraph d.toNat L).Adj x y → |χ x - χ y| ≤ Δ) →
    onorm (d := d) (conjugate Y (smoothCharge χ) - smoothCharge χ) ≤
      C/U * Δ * (variationSet χ).card

abbrev Rotations (d : Dim) := ∀ L : ℕ, [NeZero L] → (Vec d L ≃ₗᵢ[ℂ] Vec d L)

def Realizes (Y : Rotations d) (W : Probe d) (Z : Interaction d) (U : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    onorm (d := d) (conjugate (Y L)
      (hubbardModelOp (torusGraph d.toNat L) U + total (terms W L)) - Z.ham U L) ≤ δ

/-- The same Y works for all probes. The case of strength zero includes H. -/
def EffectiveLaw (d : Dim) : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∃ K : ℕ → ℝ, (∀ r, 0 < K r) ∧
    ∀ᶠ U : ℝ in atTop, ∃ Y : Rotations d,
    (∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      RotationControl (d := d) (Y L) U C) ∧
    ∀ r : ℕ, 1 ≤ r → ∀ η : ℝ, 0 ≤ η → ∀ W : Probe d,
      Allowed W r (η/U) → ∃ Z : Interaction d,
        Z.Bounds U C₀ (C * (Real.log U)^4/U + K r * η) ∧ Realizes Y W Z U

def volume (d : Dim) (U : ℝ) (L : ℕ) := (torusSites d L : ℝ) / polaronR d U ^ d.toNat
def regionVol (U : ℝ) (A : SetOfSites d L) := (A.card : ℝ) / polaronR d U ^ d.toNat

/-- The sector index is the number of electrons and allows either sign of charge. -/
def Interaction.minimum (Z : Interaction d) (U : ℝ) (L n : ℕ) [NeZero L] : ℝ :=
  groundEnergy (Z.ham U L) (electronSector (V d L × Fin 2) n)

def Interaction.Bulk (Z : Interaction d) (U a₀ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    |Z.minimum U L (torusSites d L) / torusSites d L + a₀ * exchangeJ U| ≤ δ

def Interaction.Limit (Z : Interaction d) (U a₀ : ℝ) (E : ℝ → ℝ) : Prop :=
  Z.Bulk U a₀ ∧ ∀ ρ ∈ Set.Icc (-(polaronR d U ^ d.toNat)) (polaronR d U ^ d.toNat),
    ∀ δ : ℝ, 0 < δ → ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
    IsEvenTorusSize L → ∀ n ≤ 2 * torusSites d L,
    let h := (torusSites d L : ℝ) - n
    |h / volume d U L - ρ| < τ →
    |polaronR d U ^ 2 * (Z.minimum U L n + a₀ * exchangeJ U * torusSites d L +
      2 * d.toReal * h) / volume d U L - E ρ| ≤ δ

def bondEnergy (U : ℝ) (x y : V d L) : Op d L :=
  bondHopD (d := d) x y + emptyOp x + emptyOp y - (exchangeJ U:ℂ) • singletOp x y

def regionOp (Z : Interaction d) (U : ℝ) (A : SetOfSites d L) : Op d L :=
  ((1:ℂ)/2) • (∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then
    bondEnergy (d := d) U x y else 0) +
  ((U-2*d.toReal : ℝ):ℂ) • localDoublons A + ∑ S ∈ A.powerset, Z.term L S

def grand (Z : Interaction d) (U a₀ μ : ℝ) (A : SetOfSites d L)
    (κ : V d L → ℝ) (ψ : Vec d L) : ℝ :=
  polaronR d U ^ 2 * (expect (regionOp Z U A) ψ -
    ∑ x ∈ A, κ x * expect (doubleOp x) ψ) +
    a₀ * regionVol (d := d) U A * ‖ψ‖^2 - μ * expect (chargeOp (d := d) A) ψ

def cost (U ε : ℝ) (κ : V d L → ℝ) (A : SetOfSites d L) : ℝ :=
  polaronR d U ^ 2 * ε^2 * exchangeJ U ^ 4 * ∑ x ∈ A, κ x

def Lowest (Z : Interaction d) (U a₀ μ : ℝ) (L : ℕ) [NeZero L] (p : ℝ) : Prop :=
  IsLeast (Set.image (grand Z U a₀ μ (Finset.univ : SetOfSites d L) 0)
    {ψ : Vec d L | ‖ψ‖ = 1}) (-p * volume d U L)

def FewLaw (d : Dim) : Prop :=
  ∀ C₀ C : ℝ, 0 < C₀ → 0 < C → ∀ᶠ U : ℝ in atTop,
    ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ Z : Interaction d, ∀ L : ℕ, ∀ [NeZero L],
    Even L → Z.BoundsAt U C₀ ε L → ∀ a₀ : ℝ,
    ∀ μ ∈ Set.Icc (0:ℝ) C, ∀ p : ℝ, Lowest Z U a₀ μ L p →
    ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ ψ : Vec d L, ‖ψ‖ = 1 →
      -p * volume d U L - cost (d := d) U ε κ Finset.univ ≤
        grand Z U a₀ μ Finset.univ κ ψ

end ExactHubbard
