-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology

open scoped InnerProductSpace

namespace ADHH

/-- Finite spin systems in the occupation basis of the on-site number
operators. The site dimension is four, as required here. -/
abbrev Ket (ι : Type) [Fintype ι] := EuclideanSpace ℂ (ι → Fin 4)
abbrev MapOn (ι : Type) [Fintype ι] := Ket ι →L[ℂ] Ket ι
abbrev Potential (ι : Type) [Fintype ι] := Finset ι → MapOn ι

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def entry (A : MapOn ι) (x y : ι → Fin 4) : ℂ :=
  A (EuclideanSpace.single y 1) x

/-- Identity on the complementary tensor factor. -/
def Local (S : Finset ι) (A : MapOn ι) : Prop :=
  (∀ x y, (∃ i ∉ S, x i ≠ y i) → entry A x y = 0) ∧
  ∀ x y x' y', (∀ i ∈ S, x i = x' i ∧ y i = y' i) →
    (∀ i ∉ S, x i = y i ∧ x' i = y' i) → entry A x y = entry A x' y'

def Good (G : SimpleGraph ι) (P : Potential ι) : Prop :=
  ∀ S, P S ≠ 0 → (G.induce (S : Set ι)).Connected ∧ Local S (P S) ∧
    (P S).toLinearMap.IsSymmetric

def total (P : Potential ι) : MapOn ι := ∑ S, P S

def weight (κ : ℝ) (P : Potential ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι =>
    ∑ S : Finset ι, if i ∈ S then Real.exp (κ * S.card) * ‖P S‖ else 0

def charge (n : ι → Fin 4 → ℤ) (x : ι → Fin 4) : ℤ := ∑ i, n i (x i)

def number (n : ι → Fin 4 → ℤ) : MapOn ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => (charge n i : ℂ) * x i
      map_add' := by intro x y; ext i; simp [mul_add]
      map_smul' := by intro z x; ext i; simp; ring }

def Split (n : ι → Fin 4 → ℤ) (D V : Potential ι) : Prop :=
  ∀ S x y, (charge n x ≠ charge n y → entry (D S) x y = 0) ∧
    (charge n x = charge n y → entry (V S) x y = 0)

def steps (ν ν₀ : ℝ) : ℕ := ⌊(ν/ν₀) / (1 + Real.log (ν/ν₀))^3⌋₊ - 2

def conjugate (Y : Ket ι ≃ₗᵢ[ℂ] Ket ι) (A : MapOn ι) : MapOn ι :=
  Y.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp Y.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The closed-system result with initial decay rate one. The norm of the
diagonal correction here is only first order in the inverse frequency. -/
def Closed (G : SimpleGraph ι) (M₀ C : ℝ) : Prop :=
  ∀ (n : ι → Fin 4 → ℤ) (D V : Potential ι), Good G D → Good G V → Split n D V →
    weight 1 D + 2 * weight 1 V ≤ M₀ →
    let ν₀ := 54 * Real.pi * (weight 1 D + 2 * weight 1 V)
    ∀ ν : ℝ, 0 < ν₀ → ν₀ ≤ ν → 9 * Real.pi * weight 1 V ≤ ν →
    let k := steps ν ν₀
    1 ≤ k →
    let κ := 1 / (1 + Real.log (k+1))
    ∃ (Y : Ket ι ≃ₗᵢ[ℂ] Ket ι) (D' V' : Potential ι),
      Good G D' ∧ Good G V' ∧ Split n D' V' ∧
      conjugate Y ((ν:ℂ) • number n + total D + total V) =
        (ν:ℂ) • number n + total D' + total V' ∧
      weight κ (D'-D) ≤ C * (ν₀ / ν) ∧
      weight κ V' ≤ ((2:ℝ)/3)^k * weight 1 V ∧
      ∀ A : Potential ι, Good G A → ∃ B : Potential ι, Good G B ∧
        total B = conjugate Y (total A) - total A ∧
        weight κ B ≤ C * (ν₀/ν) * weight 1 A

def lattice (D : ℕ) : SimpleGraph (Fin D → ℤ) where
  Adj x y := x ≠ y ∧ ∃ j : Fin D, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end ADHH

/-- Abanin, De Roeck, Ho and Huveneers (2017), Theorem 3.1, restricted
to finite subsets of the lattice, spin dimension four and κ₀ = 1.
The interaction bound is fixed before the correction constant. This is the
bounded-input specialization, keeping the published step count. Extension
to even fermionic potentials on periodic
lattices, uniform truncation, and second-order control are separate. -/
def NI_ADHH : Prop :=
  ∀ M₀ : ℝ, 0 < M₀ → ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Λ : Finset (Fin D → ℤ)),
    ∀ [Nonempty ↥Λ], ADHH.Closed ((ADHH.lattice D).induce (Λ : Set (Fin D → ℤ))) M₀ C

end FixedU
