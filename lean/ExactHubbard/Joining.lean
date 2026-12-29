-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Balance
public import FixedU.JoinZ
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
variable {d : Dim} {L : ℕ} [NeZero L]

/-- An ensemble represents the density matrix given by the sum of its
rank-one terms. Norms include the probabilities. -/
structure Ensemble (d : Dim) (L : ℕ) [NeZero L] where
  n : ℕ
  v : Fin n → Vec d L
  unit : ∑ i, ‖v i‖^2 = 1

namespace Ensemble

def avg (f : Ensemble d L) (A : Op d L) := ∑ i, expect A (f.v i)
def energy (f : Ensemble d L) (Z : Interaction d) (U a₀ μ : ℝ) (A : SetOfSites d L)
    (κ : V d L → ℝ) := ∑ i, grand Z U a₀ μ A κ (f.v i)

/-- Restrict to exactly D doubly occupied sites. Remove their down
electrons, keeping D as a separate auxiliary index. -/
def eraseBranch (ψ : Vec d L) (D : SetOfSites d L) : Vec d L :=
  (D.toList.map fun x => annihilate (x,(1:Fin 2))).prod
    (weighted (d := d) (fun X => if doublons (d := d) X = D then 1 else 0) ψ)

def RecordedBy (f : Ensemble d L) {n : ℕ} (r : Recorded d L n) : Prop :=
  ∃ e : Fin n ≃ (Fin f.n × SetOfSites d L),
    ∀ i, r.ψ i = eraseBranch (d := d) (f.v (e i).1) (e i).2

def defects (f : Ensemble d L) (q : ℕ) (O : Region d L) :=
  ∑ z ∈ surfaceCubes d q O, f.avg (localVacancies (cube q z) + localDoublons (cube q z))

end Ensemble

def UnionGrid (q : ℕ) (O : Region d L) : Prop :=
  ∃ B ⊆ corners d L q, O = B.biUnion (cube q)

abbrev Draw (d : Dim) (q : ℕ) := Fin d.toNat → Fin q

def ProductLaw {q : ℕ} (P : Law (Draw d q)) (B : ℝ) : Prop :=
  ∃ w : Fin d.toNat → Fin q → ℝ,
    (∀ j i, w j i ∈ Set.Icc (0:ℝ) (B/q)) ∧ (∀ j, ∑ i, w j i = 1) ∧
    ∀ t, P.weight t = ∏ j, w j (t j)

def shift {q : ℕ} (O : Region d L) (t : Draw d q) : Region d L :=
  O.image (fun x => x + fun j => ((t j).val : ZMod L))

def LowBound (Z : Interaction d) (U a₀ ε μ p C : ℝ) (q : ℕ) (O : Region d L)
    (P : Law (Draw d q)) (κ : V d L → ℝ) (f φ : Ensemble d L) (η : ℝ) : Prop :=
  let s := (q:ℝ) / polaronR d U
  let A := shift (d := d) (q := q) O
  let N := volume d U L
  let h := φ.avg (localVacancies Finset.univ)
  (-p) * P.mean (fun t => regionVol (d := d) U (A t)) - η*N - C/s * f.defects q O -
    C * (ε + 1 / polaronR d U + h/N) * s^(d.toNat-1) * (surfaceCubes d q O).card -
    P.mean (fun t => cost (d := d) U ε κ (A t)) ≤
    P.mean (fun t => f.energy Z U a₀ μ (A t) κ)

def LowLaw (d : Dim) : Prop :=
  ∀ C₀ B : ℝ, 0 < C₀ → 1 ≤ B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ Z : Interaction d, Z.Bounds U C₀ ε →
    ∀ a₀ : ℝ, Z.Bulk U a₀ → ∀ q : ℕ, 10 ≤ (q:ℝ) / polaronR d U →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ O : Region d L, UnionGrid (d := d) q O → ∀ P : Law (Draw d q), ProductLaw (d := d) P B →
    ∀ μ ∈ Set.Icc (0:ℝ) B, ∀ p : ℝ, Lowest Z U a₀ μ L p →
    ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ f φ : Ensemble d L, ∀ η ∈ Set.Icc (0:ℝ) 1,
    φ.energy Z U a₀ μ Finset.univ 0 ≤ (-p+η) * volume d U L →
    LowBound Z U a₀ ε μ p C q O P κ f φ η

def LowLineBound {Z : Interaction d} {U b : ℝ} (H : Contacts Z U b)
    (ε C δ : ℝ) (q : ℕ) (O : Region d L) (P : Law (Draw d q))
    (κ : V d L → ℝ) (f : Ensemble d L) : Prop :=
  let s := (q:ℝ) / polaronR d U
  let A := shift (d := d) (q := q) O
  let v := P.mean (fun t => regionVol (d := d) U (A t))
  (-H.p) * v + (H.m-H.m') * (lower d b * v - P.mean (fun t => f.avg (chargeOp (A t)))) -
    C/s * f.defects q O - C * (ε + 1/polaronR d U + lower d b) *
      s^(d.toNat-1) * (surfaceCubes d q O).card -
    P.mean (fun t => cost (d := d) U ε κ (A t)) - δ * volume d U L ≤
    P.mean (fun t => f.energy Z U H.a₀ H.m (A t) κ)

def LowLineLaw (d : Dim) : Prop :=
  ∀ C₀ B : ℝ, 0 < C₀ → 1 ≤ B → ∃ C b₀ : ℝ, 0 < C ∧ 0 < b₀ ∧
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop,
    ∀ ε ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction d, Z.Bounds U C₀ ε →
    ∀ H : Contacts Z U b, ∀ q : ℕ, 10 ≤ (q:ℝ) / polaronR d U →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ O : Region d L, UnionGrid (d := d) q O → ∀ P : Law (Draw d q), ProductLaw (d := d) P B →
    ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ f : Ensemble d L, LowLineBound H ε C δ q O P κ f

/-- The boundary used for the doublon penalty has thickness two lattice steps. -/
def edgeLayer (I : Region d L) :=
  I.filter fun x => ∃ y ∉ I, (torusGraph d.toNat L).Adj x y ∨
    ∃ z, (torusGraph d.toNat L).Adj x z ∧ (torusGraph d.toNat L).Adj z y

def denseRhs (f : Ensemble d L) (Z : Interaction d) (U a₀ m ε C : ℝ)
    (κ : V d L → ℝ) (I : Region d L) :=
  f.energy Z U a₀ m I κ + C * polaronR d U ^ 2 * f.avg (localDoublons (edgeLayer (d := d) I)) +
    cost (d := d) U ε κ I

end ExactHubbard
