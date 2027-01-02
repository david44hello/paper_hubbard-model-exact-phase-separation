-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Joining
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadOutside2D SquareTJ.Leaf2D
open HubbardCoexistence.Phys HubbardSurface HubbardDoping.Spin HubbardDoping.Body MeasureTheory
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure

/-- The surface and cell tests use the planar distributions and two cell
sizes. The input energies are computed before recording doublons. -/
def Dense2D (b C₀ α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw : ℝ, 1000 * w ≤ Cw ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop,
      let R := polaronR .d2 U
      ∀ αZ ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction .d2, Z.Bounds U C₀ αZ →
      ∀ H : Contacts Z U b,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ (s₀ q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc Cw S →
      ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        Eq31Pointwise (1 / 10) R n₀ s₀ L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (O : Region .d2 L),
        (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        let π_I := Exterior.law hq p l O;
        SurfaceLaw .d2 R w 10 q O π_I →
      ∀ (pL ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
      Lowest Z U H.a₀ H.m L pL →
      ∀ κ : V .d2 L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
      ∀ f g₀ : Ensemble .d2 L,
      g₀.energy Z U H.a₀ H.m Finset.univ 0 ≤ (-pL + ε) * volume .d2 U L →
      ∃ (n n' : ℕ) (ψ : Recorded .d2 L n) (φ : Recorded .d2 L n'),
        f.RecordedBy ψ ∧ g₀.RecordedBy φ ∧
        let Ψ := ψ.waves g
        let Φ := φ.waves g
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := Planar.gamma p p₁ l l₁ q W K τ η C₂ Ψ;
        (-pL) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * Planar.ref p l q K τ η Φ true + Cw * Planar.ref p l q K τ η Φ false +
            Cw * Planar.refExcess p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, Planar.measured p l K τ η Ψ (enlarged .d2 L q Q) true) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (denseRhs f Z U H.a₀ H.m αZ C₁ κ)

/-- The cubic tests use the kinetic energy on the enlarged cube. -/
def Dense3D (b C₀ : ℝ) : Prop :=
  ∃ C₂₀ : ℝ, 1 ≤ C₂₀ ∧ ∀ C₂ ≥ C₂₀, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ w ≥ C₁,
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ Cw ρ : ℝ, 1000*w ≤ Cw ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
    ∀ (τ : ℝ) (hτ : 0 < τ), ∀ S : ℝ, Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop,
    let R := polaronR .d3 U
    ∀ αZ ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction .d3, Z.Bounds U C₀ αZ →
    ∀ H : Contacts Z U b,
    let l := Exterior.side R
    ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc Cw S →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ K : Cells .d3 L R w, K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p] (hp : CellParams L p l) (hl : 2*l ≤ L),
    ∀ O : Region .d3 L, (∃ T ⊆ corners .d3 L q, O = T.biUnion (cube q)) →
    let π := Exterior.law hq p l O
    SurfaceLaw .d3 R w 10 q O π →
    ∀ (pL ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    ∀ g : TJConf (V .d3 L) → ℝ, IsLocalGauge (torusGraph 3 L) g →
    ∀ u : V .d3 L → Occupation .d3 L → ℝ, (∀ t, Spin.shiftSigns (d := .d3) t (u t)) →
    Lowest Z U H.a₀ H.m L pL →
    ∀ κ : V .d3 L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ F : Cubic.Selection L p l, Cubic.Covers F q O →
    ∀ f g₀ : Ensemble .d3 L,
    g₀.energy Z U H.a₀ H.m Finset.univ 0 ≤ (-pL + ε) * volume .d3 U L →
    ∃ (n n' : ℕ) (ψ : Recorded .d3 L n) (φ : Recorded .d3 L n'),
      f.RecordedBy ψ ∧ g₀.RecordedBy φ ∧
    let s := (q:ℝ)/R
    let QO := surfaceCubes .d3 q O
    let vectors := ψ.waves g
    let v := fun Q => Cubic.readMeanC hp hl hq O F K hτ η vectors (enlarged .d3 L q Q)
    let γ := fun Q => v Q false + max 0 (R^2 * (∑ i, kinetic .d3 (enlarged .d3 L q Q) (vectors i)) - C₂*s^3)
    let ν := Cubic.meanRef hp hl hq O K hτ η g u φ;
    (-pL) * π.mean (vol .d3 R) - ε * vol .d3 R (Finset.univ : Region .d3 L) -
      (C₁/w + C₁*ν true + Cw*ν false) * s^2 * QO.card -
      C₁/s * (∑ Q ∈ QO, v Q true) - Cw/s * (∑ Q ∈ QO, min (γ Q) (s^3)) ≤
      π.mean (denseRhs f Z U H.a₀ H.m αZ C₁ κ)

/-- Quantifiers for the density parameter of the higher support line. -/
def DenseLaw : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ ∈ Set.Ioc (0:ℝ) (1/16),
    ∀ b ∈ Set.Ioc (0:ℝ) b₀, Dense3D b C₀ ∧
    ∀ α c₀ : ℝ, alphaMin2D ≤ α → α < alphaMax2D → 0 < c₀ → c₀ ≤ 1/100 →
      Dense2D b C₀ α c₀

end ExactHubbard
