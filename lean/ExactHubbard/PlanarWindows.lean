-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarComparison
public import ExactHubbard.PlanarSchedule
public import ExactHubbard.PlainMeans
public import FixedU.PlanarFractions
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
open MeasureTheory CellSurface GlueAverage GluePrice
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open Join Restore
variable {C₀ C₁ Cw C₂ cT c₀ cp b w ς ζ R e τ η : ℝ} {q : ℕ}

lemma dyadic (h : CorrectPeriod R (ς*ζ) q) :
    ∃ kc : ℕ, ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) ∧ ((2^kc:ℕ):ℝ) ≤ ς*ζ*R ∧ 2^kc ∣ q := by
  obtain ⟨k,hk,hk',hdiv⟩ := h
  refine ⟨k,?_,by push_cast; exact hk,(pow_dvd_pow 2 (Nat.le_succ k)).trans hdiv⟩
  push_cast
  rw [pow_succ] at hk'
  linarith


def WindowComparison (C₀ C₁ Cw C₂ b w η cT c₀ ρ e S₀ : ℝ) (N : ℕ) (τ₀ ε₀ : ℝ) : Prop :=
  ∀ (S : ℝ), S₀ ≤ S →
  ∀ (n : ℕ), N ≤ n → ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
  ∀ᶠ U : ℝ in atTop,
    let R := polaronR .d2 U
    let l := smallCellSide2D R
    let l₁ := largeCellSide2D R (1/100) w
    ∀ ε ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction .d2, Z.Bounds U C₀ ε →
    ∀ P : Contacts Z U b,
    ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc S₀ S →
      NoReadGeometry2D R w q l l₁ →
    ∀ (W : Window), W.n = n → W.α = alphaMin2D → W.δ = 1/16 → W.stop ≤ q →
      R ^ (1-(1:ℝ)/10/2) ≤ (W.s:ℝ) → (W.s:ℝ) ≤ R →
    ∀ μ : ℝ, |kappaConst .d2 - R^2*μ| ≤ e →
    ∀ x : ℝ, 0 < x →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ (D : WeakExchange.Grid .d2 L q) (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ p p₁ : ℕ, ∀ [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ {ξ cp : ℝ} {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}, ξ ≤ e →
      Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ T →
      Comparison P ε C₁ Cw C₂ τ η x hq p p₁ l l₁ W K

def SurfaceSchedule (C₀ C₂ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 24 ≤ C₁ ∧
    ∀ b ∈ Set.Ioc (0:ℝ) (1/16), ∀ w : ℝ, C₁ ≤ w →
      ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
      ∀ η ∈ Set.Ioc (0:ℝ) η₀,
      ∃ Cw : ℝ, 1000*w ≤ Cw ∧
      ∀ cT c₀ : ℝ, 0 < cT → 0 < c₀ →
      ∃ (e S₀ : ℝ) (N : ℕ) (τ₀ ε₀ : ℝ), e ∈ Set.Ioc (0:ℝ) 1 ∧ Cw ≤ S₀ ∧
        1 ≤ N ∧ 0 < τ₀ ∧ 0 < ε₀ ∧ WindowComparison C₀ C₁ Cw C₂ b w η cT c₀ ρ e S₀ N τ₀ ε₀

lemma ref_small {v B : ℝ} (hv : 0 < v) (hB : 0 < B) (hT : 0 < cT) (hc : 0 < c₀) :
    ∃ e ∈ Set.Ioc (0:ℝ) 1,
      5000*(1+2*B)*e ≤ cT*c₀*v ∧ 5000*(1+2*B)*e ≤ v := by
  let A := 5000*(1+2*B)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨min 1 (min (cT*c₀*v/A) (v/A)),⟨by positivity,min_le_left _ _⟩,?_,?_⟩
  · exact (le_div_iff₀' ha).mp ((min_le_right _ _).trans (min_le_left _ _))
  · exact (le_div_iff₀' ha).mp ((min_le_right _ _).trans (min_le_right _ _))

end PlanarCost

end ExactHubbard.Coherent
