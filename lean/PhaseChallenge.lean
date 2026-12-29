-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Lattice and Fock definitions adapted under the Apache License 2.0.
module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic

@[expose] public section

noncomputable section

namespace HubbardCoexistence

/-! ## The model -/

section ModelPart

/-- Spatial dimension of the hypercubic lattice `Λ = (ℤ / Lℤ)^d`: `d = 2` (square) or `d = 3` (simple cubic). -/
inductive Dim where
  | d2
  | d3
  deriving DecidableEq, Repr

/-- Natural-number dimension `2` or `3`. -/
def Dim.toNat : Dim → ℕ
  | .d2 => 2
  | .d3 => 3

/-- Real-number dimension `2` or `3`. -/
def Dim.toReal : Dim → ℝ
  | .d2 => 2
  | .d3 => 3

/-- Which of the two Hamiltonians is considered: centered repulsive Hubbard or projected `t-J`. -/
inductive Model where
  | hubbard
  | tJ
  deriving DecidableEq, Repr

/-- Admissible even torus side length `L ≥ 4` (Section 1.1). -/
def IsEvenTorusSize (L : ℕ) : Prop :=
  4 ≤ L ∧ Even L

/-- Number of lattice sites `N = L^d` on the torus `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1`. -/
def torusSites (d : Dim) (L : ℕ) : ℕ :=
  L ^ d.toNat

/-- Effective antiferromagnetic exchange coupling `J = 4 / U` in unit-hopping convention `t = 1`, for `U > 0`. -/
def exchangeJ (U : ℝ) : ℝ :=
  4 / U

/-- The length scale `R = J^{-1 / (d + 2)} = (4 / U)^{-1 / (d + 2)}`, for `U > 0`. -/
def polaronR (d : Dim) (U : ℝ) : ℝ :=
  (exchangeJ U) ^ (-(1 : ℝ) / (d.toReal + 2))

/-- Hole density `δ = h / N` on `Λ = (ℤ / Lℤ)^d`, for `L ≥ 1` and `h ≤ N`. -/
def holeDensity (d : Dim) (L h : ℕ) : ℝ :=
  (h : ℝ) / (torusSites d L : ℝ)

/-- Hubbard excess energy `X_h = E_h - E_0 - h (U / 2 - 2 d)`. -/
def excessX (d : Dim) (E_h E_0 U : ℝ) (h : ℕ) : ℝ :=
  E_h - E_0 - (h : ℝ) * (U / 2 - 2 * d.toReal)

/-- Projected `t-J` excess energy `Y_h = F_h - F_0 + 2 d h`. -/
def excessY (d : Dim) (F_h F_0 : ℝ) (h : ℕ) : ℝ :=
  F_h - F_0 + 2 * d.toReal * (h : ℝ)

end ModelPart

/-! ## Fermionic Fock space and the Hubbard and projected `t-J` Hamiltonians (Section 1.1) -/

section FockPart

open scoped BigOperators InnerProductSpace

section Fermions
attribute [local instance high] FiniteDimensional.finiteDimensional_self

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fermionic Fock space over the orbitals `ι`, in the occupation-number basis: the basis vector
of `S : Finset ι` has exactly the orbitals in `S` occupied. -/
abbrev Fock (ι : Type*) [Fintype ι] : Type _ := EuclideanSpace ℂ (Finset ι)

/-- Exchange sign of two orbitals in a fixed enumeration of `ι`. -/
def orbSign (k i : ι) : ℝ :=
  if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1

/-- Jordan--Wigner sign `(-1)^{number of occupied orbitals of S before i}`. -/
def jwSign (i : ι) (S : Finset ι) : ℝ := ∏ k ∈ S, orbSign k i

/-- Annihilation operator `c_i`. -/
def annihilate (i : ι) : Module.End ℂ (Fock ι) where
  toFun ψ := WithLp.toLp 2 fun S => if i ∈ S then 0 else (jwSign i S : ℂ) * ψ (insert i S)
  map_add' ψ χ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' z ψ := by
    ext S
    by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Creation operator `c_i†`, the adjoint of `c_i`. -/
def create (i : ι) : Module.End ℂ (Fock ι) := LinearMap.adjoint (annihilate i)

/-- Vectors with exactly `n` electrons. -/
def electronSector (ι : Type*) [Fintype ι] (n : ℕ) : Submodule ℂ (Fock ι) where
  carrier := {ψ | ∀ S : Finset ι, S.card ≠ n → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The infimum of the real part of `⟨ψ, A ψ⟩` over unit vectors of `K`. For a self-adjoint `A`, like the
Hamiltonians below, `⟨ψ, A ψ⟩` is real, and this is the ground energy of `A` on the subspace `K`. By the
convention for `sInf ∅` the value is `0` when `K` is the zero space, which does not occur
in the theorems. -/
def groundEnergy (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι)) : ℝ :=
  sInf {r : ℝ | ∃ ψ : Fock ι, ψ ∈ K ∧ ‖ψ‖ = 1 ∧ r = (⟪ψ, A ψ⟫_ℂ).re}

end Fermions

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Electron number `n_x = ∑_σ c†_{xσ} c_{xσ}`. -/
def siteNumber (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, create (x, σ) * annihilate (x, σ)

/-- Nearest-neighbour hopping with unit amplitude,
`V_hop = -∑_{⟨xy⟩,σ} (c†_{xσ} c_{yσ} + c†_{yσ} c_{xσ})`, written as a sum over ordered pairs. -/
def hoppingOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  -∑ x : V, ∑ y : V, if G.Adj x y then
      ∑ σ : Fin 2, create (x, σ) * annihilate (y, σ) else 0

/-- Centered Hubbard Hamiltonian `H = V_hop + (U/2) ∑_x (n_x - 1)^2`, repulsive for `U > 0`. -/
def hubbardOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + ((U / 2 : ℝ) : ℂ) • ∑ x : V, (siteNumber x - 1) ^ 2

/-- The three Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- Local spin component `S^a_x = ∑_{σ,τ} c†_{xσ} (σ^a_{στ} / 2) c_{xτ}`. It vanishes on empty and on
doubly occupied sites. -/
def spinOp (a : Fin 3) (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  ∑ σ : Fin 2, ∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))

/-- Projection onto single occupation of `x`, as the polynomial `n_x (2 - n_x)`. -/
def singleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) := siteNumber x * (2 - siteNumber x)

/-- Singlet projection `P_{xy}` of two distinct sites: zero unless both are singly occupied, and
`1/4 - S_x · S_y` there. -/
def singletOp (x y : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (1 / 4 : ℂ) • (singleOp x * singleOp y) - ∑ a : Fin 3, spinOp a x * spinOp a y

/-- An occupation set without doubly occupied sites. -/
def NoDouble (S : Finset (V × Fin 2)) : Prop := ∀ x : V, ¬((x, 0) ∈ S ∧ (x, 1) ∈ S)

instance : DecidablePred (NoDouble (V := V)) := fun S => by unfold NoDouble; infer_instance

/-- The projected space without double occupation. -/
def projectedSpace (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℂ (Fock (V × Fin 2)) where
  carrier := {ψ | ∀ S : Finset (V × Fin 2), ¬NoDouble S → ψ S = 0}
  add_mem' hψ hχ S hS := by simp [hψ S hS, hχ S hS]
  zero_mem' S _ := by simp
  smul_mem' z ψ hψ S hS := by simp [hψ S hS]

/-- The projection `Π` onto `projectedSpace`. -/
def projectionOp (V : Type*) [Fintype V] [DecidableEq V] :
    Module.End ℂ (Fock (V × Fin 2)) where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S then ψ S else 0
  map_add' ψ χ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]
  map_smul' z ψ := by
    ext S
    by_cases h : NoDouble S <;> simp [h]

/-- Projected `t-J` Hamiltonian `H_{tJ} = Π V_hop Π - J ∑_{⟨xy⟩} P_{xy}`. The sum over unoriented
bonds is written as half the sum over ordered pairs. -/
def tJOp (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) : Module.End ℂ (Fock (V × Fin 2)) :=
  projectionOp V * hoppingOp G * projectionOp V -
    ((J / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- Hubbard ground energy with `n` electrons on the finite graph `G`, for `n ≤ 2 |V|`. -/
def hubbardEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (hubbardOp G U) (electronSector (V × Fin 2) n)

/-- Projected `t-J` ground energy with `n` electrons on the finite graph `G`, for `n ≤ |V|`. -/
def tJEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (J : ℝ) (n : ℕ) : ℝ :=
  groundEnergy (tJOp G J) (projectedSpace V ⊓ electronSector (V × Fin 2) n)

end Lattice

section Torus

/-- Sites of the periodic lattice `(ℤ / Lℤ)^d`, for `L ≥ 1`. -/
abbrev Site (d L : ℕ) : Type := Fin d → ZMod L

/-- Nearest-neighbour graph of `(ℤ / Lℤ)^d`. -/
def torusGraph (d L : ℕ) : SimpleGraph (Site d L) where
  Adj x y := x ≠ y ∧ ∃ j : Fin d, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (d L : ℕ) : DecidableRel (torusGraph d L).Adj := fun x y => by
  unfold torusGraph; infer_instance

variable (d : Dim) (L : ℕ) [NeZero L] (U : ℝ)

/-- Hubbard ground energy `E_h` at `N - h` electrons on `(ℤ / Lℤ)^d`, for `h ≤ N`. (For `h > N` the
truncated subtraction gives zero electrons.) -/
def torusE (h : ℕ) : ℝ := hubbardEnergy (torusGraph d.toNat L) U (torusSites d L - h)

/-- Projected `t-J` ground energy `F_h` at `h` holes and `J = 4 / U` on `(ℤ / Lℤ)^d`, for `U > 0` and `h ≤ N`. -/
def torusF (h : ℕ) : ℝ := tJEnergy (torusGraph d.toNat L) (exchangeJ U) (torusSites d L - h)

/-- `X_h = E_h - E_0 - h (U/2 - 2d)`. -/
def torusX (h : ℕ) : ℝ := excessX d (torusE d L U h) (torusE d L U 0) U h

/-- `Y_h = F_h - F_0 + 2 d h`. -/
def torusY (h : ℕ) : ℝ := excessY d (torusF d L U h) (torusF d L U 0) h

end Torus

end FockPart

/-! ## The exchange density (Section 1.1) -/

section ExchangePart

open scoped BigOperators

section Exchange

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of the singlet projections over the unoriented bonds of `G`. -/
def exchangeOp (G : SimpleGraph V) [DecidableRel G.Adj] : Module.End ℂ (Fock (V × Fin 2)) :=
  ((1 / 2 : ℝ) : ℂ) • ∑ x : V, ∑ y : V, if G.Adj x y then singletOp x y else 0

/-- `A(G)`: the maximum of the exchange sum over unit vectors with one electron on every site, written
as minus the ground energy of its negative. -/
def undopedMax (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  -groundEnergy (-exchangeOp G)
    (projectedSpace V ⊓ electronSector (V × Fin 2) (Fintype.card V))

end Exchange

/-- The exchange density on even tori. The library proves that this limit superior is a positive limit for both dimensions. -/
def exchangeDensity (d : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => undopedMax (torusGraph d (2 * n + 4)) / ((2 * n + 4 : ℕ) : ℝ) ^ d)
    Filter.atTop

end ExchangePart

/-! ## Ground states -/

section StatesPart

open scoped BigOperators InnerProductSpace

section Vectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Expectation `tr (A ρ)` of a self-adjoint operator in the state with density operator `ρ`. -/
def stateExpect (A ρ : Module.End ℂ (Fock ι)) : ℝ := (LinearMap.trace ℂ (Fock ι) (A * ρ)).re

/-- Ground states of a self-adjoint operator `A` on `K`, pure or mixed: positive operators `ρ` of trace one that are carried by
`K` and have the lowest expectation of `A`. -/
def IsGroundState (A : Module.End ℂ (Fock ι)) (K : Submodule ℂ (Fock ι))
    (ρ : Module.End ℂ (Fock ι)) : Prop :=
  ρ.IsPositive ∧ LinearMap.trace ℂ (Fock ι) ρ = 1 ∧ LinearMap.range ρ ≤ K ∧
    stateExpect A ρ = groundEnergy A K

end Vectors

end StatesPart
end HubbardCoexistence
namespace HubbardFerro
open Filter Topology MeasureTheory HubbardCoexistence
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder ENNReal

/-! ## The Hubbard and projected `t-J` models (Section 1.1) -/

section Models

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-occupancy projection `n_{x↑} n_{x↓}` at site `x`. -/
def doubleOp (x : V) : Module.End ℂ (Fock (V × Fin 2)) :=
  (create (x, (0 : Fin 2)) * annihilate (x, (0 : Fin 2))) *
    (create (x, (1 : Fin 2)) * annihilate (x, (1 : Fin 2)))

/-- The Hubbard Hamiltonian `H = -∑_{⟨x,y⟩,σ} (c*_{xσ} c_{yσ} + c*_{yσ} c_{xσ}) + U ∑_x n_{x↑} n_{x↓}`
of Section 1.1. On a fixed electron-number sector it differs from the centered Hamiltonian
`HubbardCoexistence.hubbardOp` by an additive constant, so both have the exact same ground states. -/
def hubbardModelOp (G : SimpleGraph V) [DecidableRel G.Adj] (U : ℝ) :
    Module.End ℂ (Fock (V × Fin 2)) :=
  hoppingOp G + (U : ℂ) • ∑ x : V, doubleOp x

/-- Ground states, pure or mixed, of the Hubbard Hamiltonian `H` on `(ℤ / Lℤ)^d` with `N - h` electrons. -/
def IsHubbardGround (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ)
    (ρ : Module.End ℂ (Fock (Site d.toNat L × Fin 2))) : Prop :=
  IsGroundState (hubbardModelOp (torusGraph d.toNat L) U)
    (electronSector (Site d.toNat L × Fin 2) (torusSites d L - h)) ρ
end Models

/-! ## Continuum Fermi constants (Sections 1.1 and 1.3) -/

section Constants

/-- Volume `τ_d` of the unit ball in `ℝ^d`: `τ_2 = π`, `τ_3 = 4π / 3`. -/
def unitBallVol : Dim → ℝ
  | .d2 => Real.pi
  | .d3 => 4 * Real.pi / 3

/-- The semiclassical constant `L_{1,d} = (1 / (1 + d/2)) * τ_d / (2π)^d`. -/
def fermiL1 (d : Dim) : ℝ :=
  (1 + d.toReal / 2)⁻¹ * (unitBallVol d / (2 * Real.pi) ^ d.toNat)

/-- Density `ϱ(m) = (τ_d / (2π)^d) m^{d/2}` of spinless fermions with Fermi energy `m ≥ 0` in `ℝ^d`. -/
def fermiDensity (d : Dim) (m : ℝ) : ℝ :=
  (unitBallVol d / (2 * Real.pi) ^ d.toNat) * m ^ (d.toReal / 2)

/-- The constant `κ_d > 0` satisfying `L_{1,d} κ_d^{1 + d/2} = a`. -/
def kappaConst (d : Dim) : ℝ :=
  (exchangeDensity d.toNat / fermiL1 d) ^ (2 / (d.toReal + 2))

/-- The critical scaled hole density `ρ_* = ϱ(κ_d)`. -/
def rhoStarConst (d : Dim) : ℝ :=
  fermiDensity d (kappaConst d)
end Constants
/-- Probability of occupation basis configuration `S` in a density operator `ρ`. -/
def basisProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Module.End ℂ (Fock ι)) (S : Finset ι) : ℝ :=
  (⟪EuclideanSpace.single S (1 : ℂ), ρ (EuclideanSpace.single S (1 : ℂ))⟫_ℂ).re
end HubbardFerro
namespace WeakExchange

open Filter Topology HubbardCoexistence HubbardFerro
/-- Canonical sequence of even sides. -/
def side (n : ℕ) : ℕ := 2 * n + 4

/-- The q-by-...-by-q half-open lattice cube based at z, with periodic wrap. -/
def cube {D L : ℕ} [NeZero L] (q : ℕ) (z : Site D L) : Finset (Site D L) :=
  Finset.univ.filter fun y => ∀ j, (y j - z j).val < q
def rounded (d : Dim) (δ : ℝ) (n : ℕ) := ⌊δ * (torusSites d (side n) : ℝ)⌋₊
end WeakExchange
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

/-- Upper thermodynamic envelope on the canonical even tori. Theorem 1.1
also proves convergence to this function for sufficiently large repulsion. -/
def hubEnergy (d : Dim) (U δ : ℝ) : ℝ :=
  limsup (fun n => hubExcess d U (side n) (rounded d δ n)) atTop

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

end FixedU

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

def onorm {d : Dim} {L : ℕ} [NeZero L] (A : Op d L) : ℝ :=
  ‖LinearMap.toContinuousLinearMap A‖

end FixedU

namespace HubbardCoexistence.Phys

structure SignRule (ι : Type*) where
  sgn : ι → ι → ℝ
  sq_one : ∀ k i, sgn k i * sgn k i = 1
  anti : ∀ k i, k ≠ i → sgn i k = -sgn k i

variable {ι : Type*} [DecidableEq ι]

/-- Amplitude of `c†_a c_b` on the basis vector `S` when `b ∈ S` and `a ∉ S`, with the signs of `s`. -/
def hopAmp (s : SignRule ι) (a b : ι) (S : Finset ι) : ℝ :=
  ∏ k ∈ S.erase b, s.sgn k a * s.sgn k b

/-- Occupation set after one electron moves from `b` to `a`. -/
def hopTo (a b : ι) (S : Finset ι) : Finset ι := insert a (S.erase b)

variable {V : Type*} [Fintype V] [DecidableEq V]

def stdSign (ι : Type*) [Fintype ι] : SignRule ι where
  sgn k i := if Fintype.equivFin ι k < Fintype.equivFin ι i then -1 else 1
  sq_one k i := by split_ifs <;> norm_num
  anti k i h := by
    have hne : Fintype.equivFin ι k ≠ Fintype.equivFin ι i := fun e => h ((Fintype.equivFin ι).injective e)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]

end HubbardCoexistence.Phys

namespace HubbardCoexistence.Phys
variable {V : Type*} [Fintype V] [DecidableEq V]

def comapSign {ι ι' : Type*} (f : ι ≃ ι') (s : SignRule ι') : SignRule ι where
  sgn k i := s.sgn (f k) (f i)
  sq_one _ _ := s.sq_one _ _
  anti _ _ h := s.anti _ _ fun h' => h (f.injective h')

end HubbardCoexistence.Phys

namespace FixedU
open HubbardCoexistence

open HubbardCoexistence.Phys
open scoped InnerProductSpace

namespace Swap
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Gauge (s : SignRule ι) (g : Finset ι → ℝ) : Prop :=
  (∀ X, g X * g X = 1) ∧ ∀ a b X, b ∈ X → a ∉ X →
    hopAmp s a b X = g (hopTo a b X) * g X * hopAmp (stdSign ι) a b X

end Swap

namespace Spin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance pull._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

def pull (e : ι ≃ ι) (g : Finset ι → ℝ) (x : Fock ι) : Fock ι :=
  WithLp.toLp 2 fun S => (g S : ℂ) * x (S.map e.toEmbedding)

def Signs (e : ι ≃ ι) (g : Finset ι → ℝ) : Prop :=
  Swap.Gauge (comapSign e (stdSign ι)) g

def Transports (e : ι ≃ ι) (g : Finset ι → ℝ)
    (A B : Module.End ℂ (Fock ι)) : Prop :=
  ∀ ψ, A (pull e g ψ) = pull e g (B ψ)

variable {d : Dim} {L : ℕ} [NeZero L]

abbrev shiftO (t : V d L) := Equiv.prodCongr (Equiv.addLeft t) (Equiv.refl (Fin 2))
abbrev shiftS (t : V d L) := (Equiv.addLeft t).finsetCongr
abbrev shiftSigns (t : V d L) := Signs (shiftO (d := d) t)

end Spin

abbrev Occupation (d : Dim) (L : ℕ) := Finset (V d L × Fin 2)

variable {d : Dim} {L : ℕ} [NeZero L]

def localElectrons (S : SetOfSites d L) : Op d L := ∑ x ∈ S, siteNumber x

def OutsideCommute (S : SetOfSites d L) (A : Op d L) : Prop :=
  ∀ x : V d L, x ∉ S → ∀ σ : Fin 2,
    Commute A (annihilate (x, σ)) ∧ Commute A (create (x, σ))

namespace ADHH

def lattice (D : ℕ) : SimpleGraph (Fin D → ℤ) where
  Adj x y := x ≠ y ∧ ∃ j : Fin D, y = x + Pi.single j 1 ∨ x = y + Pi.single j 1
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp fun _ hj => hj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end ADHH

namespace BeforeCut

abbrev Family (d : Dim) (L : ℕ) [NeZero L] := SetOfSites d L → Op d L
abbrev Series (d : Dim) := ℕ → Recipe d

/-- One translation-invariant potential on the infinite lattice, indexed by
the size of the support. Each size involves only finitely many shapes. -/
def Shapes (P : Series d) : Prop :=
  ∀ n, ∀ sh ∈ P n, sh.sites.card = n ∧
    ((ADHH.lattice d.toNat).induce (sh.sites : Set (Offset d))).Connected

def total (A : Family d L) : Op d L := ∑ S, A S

def Local (A : Family d L) : Prop :=
  ∀ S, (A S ≠ 0 → ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected) ∧
    OutsideCommute S (A S) ∧ Commute (A S) (localElectrons S)

def Hermitian (A : Family d L) : Prop := ∀ S, (A S).IsSymmetric

def Covariant (A : Family d L) : Prop :=
  ∀ (t : V d L) (u : Occupation d L → ℝ), Spin.shiftSigns (d := d) t u →
    ∀ S, Spin.Transports (Spin.shiftO (d := d) t) u (A S) (A (Spin.shiftS (d := d) t S))

/-- A finite-range perturbation on connected sets of the infinite lattice.
The range bounds the number of sites. See `Allowed` for the operator and norm conditions. -/
structure Probe (d : Dim) where
  range : ℕ
  recipe : Series d
  shapes : Shapes recipe
  finite : ∀ n > range, recipe n = []

end BeforeCut
end FixedU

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

local instance ExactLaw._proof_1 : Nat.AtLeastTwo (1 + 1) := Nat.instAtLeastTwoHAddOfNat 1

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
translation may depend on both the state and the family. We allow any nonempty disjoint family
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

/-- A torus side in the nonzero branch carries the required instance. -/
theorem perturbedExcess._proof_1 (L : ℕ) (x : ¬ L = 0) : NeZero L := ⟨x⟩

def perturbedExcess {d : Dim} (W : Probe d) (U : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := perturbedExcess._proof_1 L (by assumption)
    (perturbedE W U L h - perturbedE W U L 0 + 2*d.toReal*h) / torusSites d L

def StabilityLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1/2 → ∀ r₀ : ℕ, 1 ≤ r₀ →
    ∃ U₀ ε : ℝ, 0 < U₀ ∧ 0 < ε ∧ ∀ U ≥ U₀, ∀ W : Probe d,
      Allowed W r₀ (ε / U) → ∃ e : ℝ → ℝ,
        HasLimit d (perturbedExcess W U) e ∧ Affinity d U ν e


/-- Theorem 1.1. For `0 < ν < 1/2` and sufficiently large fixed `U`, exact affinity on `Band d U ν` in the limit along even tori. -/
def theorem_1_1 : Prop := ∀ d : Dim, ExactLaw d

/-- Corollary 1.2. Existence, maximality and the limits of the two densities. -/
def corollary_1_2 : Prop := ∀ d : Dim, EndsLaw d

/-- Theorem 1.3. For `0 < ν < 1/2` and sufficiently large fixed `U`, ground states with density in `Band d U ν` have few intermediate-charge cubes after a suitable translation at the scales in `SpatialLaw`. -/
def theorem_1_3 : Prop := ∀ d : Dim, SpatialLaw d

/-- Theorem 1.4. For `0 < ν < 1/2` and fixed `r₀ ≥ 1`, the limit and affinity persist at large `U` for the translation-covariant interactions in `Allowed`, with self-adjoint number-conserving terms on connected supports of at most `r₀` sites and sum of norms per site at most `ε/U`. -/
def theorem_1_4 : Prop := ∀ d : Dim, StabilityLaw d

theorem theorem_1_1_proved : theorem_1_1 := by
  sorry

theorem corollary_1_2_proved : corollary_1_2 := by
  sorry

theorem theorem_1_3_proved : theorem_1_3 := by
  sorry

theorem theorem_1_4_proved : theorem_1_4 := by
  sorry

end ExactHubbard
