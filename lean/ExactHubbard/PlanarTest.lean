-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideMeasures
public import ExactHubbard.WidePay
public import ExactHubbard.CubicTest
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open Join Restore
def AtSum (L l q kc : ℕ) [NeZero L] (hq : 2 ≤ q)
    (C₀ R w ς ζ θ a c b δμ : ℝ) : Prop :=
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    2*q < L → 1 ≤ R → (l:ℝ) ≤ R →
    10*w*R ≤ (gap R w:ℝ) → (gap R w:ℝ) ≤ 11*w*R →
    8*w*R + 4*R + 4*l ≤ (gap R w:ℝ) + 3 →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    let O := S_O.biUnion (cube q)
    let ρ := Exterior.law hq p l O
    (∀ z : GlueAverage.Draw .d2 L q p l, (left O z).Nonempty ∧ (right (gap R w) O z).Nonempty) →
    ∀ {U m p₀ ε a₀ b₀ : ℝ} {Z : Interaction .d2}, AllowedAt Z L U C₀ b₀ ε m →
      Lowest Z U a₀ m L p₀ → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      |a₀ - exchangeDensity 2| ≤ ε → R = polaronR .d2 U →
    ∀ k : V .d2 L → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope .d2 U m C₀
    |μ - kappaConst .d2| ≤ δμ →
    ∀ {M δ : ℝ}, 0 ≤ M → δ ∈ Set.Icc (0:ℝ) 1 →
      seaBulkDefect .d2 L R μ + 2*ε + p₀ ≤ M →
    ∀ {n n' : ℕ} {X Y : Ensemble .d2 L} {ψ : Recorded .d2 L n} {φ : Recorded .d2 L n'},
      X.RecordedBy ψ → Y.RecordedBy φ →
    ∀ {a' : V .d2 L → Occupation .d2 L → ℝ} (hu : ∀ t, Spin.shiftSigns (d := .d2) t (a' t)),
    Y.energy Z U a₀ m Finset.univ 0 ≤ (-p₀+δ)*volume .d2 U L →
    -p₀ * ρ.mean (vol .d2 R) - δ * volume .d2 U L ≤
      ρ.mean (denseRhs X Z U a₀ m ε (272*Dim.d2.toNat) k) +
      drawsPrice (p := p) (l := l) hq K O kc ς ζ θ a c b
        (projectedFamily (numbered ψ) v)
        (fun t => projectedFamily (movedRecord (numbered φ) (hu t)) v) +
      (walls .d2 C₀ / R + M * shellCoeff .d2 * w) * area q R O


def interfaceCost (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window) (K : Cells .d2 L R w)
    (C₁ Cw C₂ b τ η : ℝ) (O : Region .d2 L) (f : Family (Fin n) L) :=
  let s := (q:ℝ)/R
  let X := surfaceCubes .d2 q O
  (C₁/w + C₁ * (12*b) + 1/w)*s*(X.card:ℝ) +
    C₁/s * (∑ i ∈ X, labelEmpty p l q K τ η f i) +
    Cw/s * (∑ i ∈ X, min (gamma p p₁ l l₁ q W K τ η C₂ f i) (s^2))

def Comparison {U : ℝ} {Z : Interaction .d2} {b : ℝ}
    (H : Contacts Z U b) (ε C₁ Cw C₂ τ η x : ℝ) (hq : 2 ≤ q)
    (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L (polaronR .d2 U) w) : Prop :=
  let R := polaronR .d2 U
  ∀ {g : TJConf (V .d2 L) → ℝ} {u : V .d2 L → Occupation .d2 L → ℝ},
    IsLocalGauge (torusGraph 2 L) g → (∀ t, Spin.shiftSigns (d := .d2) t (u t)) →
    ∀ (v : V .d2 L → ℝ), (∀ y, v y ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ (S : Region .d2 L), S ⊆ corners .d2 L q →
    let O := S.biUnion (cube q)
    let ρ := Exterior.law hq p l O
    O.Nonempty → Oᶜ.Nonempty →
    ∀ {n : ℕ} {f : Ensemble .d2 L} {ψ : Recorded .d2 L n}, f.RecordedBy ψ →
    -H.p * ρ.mean (vol .d2 R) - x * volume .d2 U L ≤
      ρ.mean (denseRhs f Z U H.a₀ H.m ε (272*Dim.d2.toNat) v) +
      interfaceCost p p₁ l l₁ q W K C₁ Cw C₂ b τ η O (projectedFamily (numbered ψ) g)

theorem interface_le {C₁ Cw v : ℝ} (hv : 2*Cw*v ≤ 1/w)
    (hR : 0 < R) (W : Window) (K : Cells .d2 L R w) (f : Family (Fin n) L) :
    let s := (q:ℝ)/R
    let X := surfaceCubes .d2 q O
    (C₁/w+C₁*(12*b)+Cw*v+Cw*v)*s*(X.card:ℝ) +
      C₁/s * (∑ i ∈ X, labelEmpty p l q K τ η f i) +
      Cw/s * (∑ i ∈ X, min (gamma p p₁ l l₁ q W K τ η C₂ f i) (s^2)) ≤
    interfaceCost p p₁ l l₁ q W K C₁ Cw C₂ b τ η O f := by
  intro s X
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (div_nonneg (Nat.cast_nonneg q) hR.le))
    (Nat.cast_nonneg _)) le_rfl) le_rfl
  linarith only [hv]

end PlanarCost

end ExactHubbard.Coherent
