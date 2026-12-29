-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlanarRead
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro

open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadOutside2D SquareTJ.Leaf2D
open HubbardCoexistence.Phys HubbardSurface HubbardDoping.Spin HubbardDoping.Body MeasureTheory
open HubbardCoexistence.Phys.Measurement HubbardCoexistence.Phys.PhaseMeasure

/-- The surface energy of Section 4. The wave used for the kinetic and
spin measurements is the vacancy-gauge image of the same Fock vector. -/
def surfaceZ {d : Dim} {L : ℕ} [NeZero L] (Z : Perturbation d)
    (aZ R m : ℝ) (I : Region d L) (g : TJConf (V d L) → ℝ) (ψ : Vec d L) :=
  surfaceEnergy d R (R^2*m) I (LocalGauge.gauged g ψ) +
    R^2 * Spin.localZ Z I ψ + (aZ - exchangeDensity d.toNat) * vol d R I * ‖ψ‖^2

def MinimumAt {d : Dim} {L : ℕ} [NeZero L] (Z : Perturbation d)
    (aZ R m p : ℝ) (g : TJConf (V d L) → ℝ) : Prop :=
  IsLeast (Set.image (surfaceZ Z aZ R m Finset.univ g)
    {ψ : Vec d L | ψ ∈ projectedSpace (V d L) ∧ ‖ψ‖ = 1})
    ((-p) * vol d R (Finset.univ : Region d L))

/-- The vector version of Proposition 4.1 in dimension two. The reference-state error ε is
independent of ε₀, the allowed strength of the tail of the perturbation.
The planar observables are the no-reading complex ones. -/
def Join2DVector (C₀ α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw δμ : ℝ, 1000 * w ≤ Cw ∧ 0 < δμ ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (J : ℝ), 0 < J → R = polaronR .d2 (4/J) →
      ∀ Z : Perturbation .d2, Z.Admissible J C₀ ε₀ → ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ →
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
      ∀ (m p_L ε : ℝ), |R ^ 2 * m - kappaConst .d2| ≤ δμ → p_L ≤ 1 / w ^ 2 → 0 ≤ ε → ε ≤ 1 →
      ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
      MinimumAt (L := L) Z aZ R m p_L g →
      ∀ ψ φ : Vec .d2 L, ψ ∈ projectedSpace (V .d2 L) → φ ∈ projectedSpace (V .d2 L) →
        ‖ψ‖ = 1 → ‖φ‖ = 1 →
        surfaceZ Z aZ R m Finset.univ g φ ≤ (-p_L + ε) * vol .d2 R (Finset.univ : Region .d2 L) →
        let Ψ := LocalGauge.gauged g ψ
        let Φ := LocalGauge.gauged g φ
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := gamma2D_physC p p₁ l l₁ q W K τ η C₂ Finset.univ Ψ;
        (-p_L) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * nuEmpty2DC p l q K τ η Φ + Cw * nuBad2DC p l q K τ η Φ +
            Cw * nuD2DC p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, vEmptyNoRead2DC p l q K τ η Finset.univ Ψ Q) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (fun I => surfaceZ Z aZ R m I g ψ)

/-- Expectations of quadratic energies are summed before testing the
reference state's near-minimality. Both inputs can have arbitrary records. -/
def surfaceRecorded {d : Dim} {L n : ℕ} [NeZero L] (Z : Perturbation d)
    (aZ R m : ℝ) (I : Region d L) (g : TJConf (V d L) → ℝ) (ψ : Recorded d L n) : ℝ :=
  ∑ i, surfaceZ Z aZ R m I g (ψ.ψ i)

/-- Proposition 4.1 in dimension two. The reference-state error ε is
independent of ε₀, the allowed strength of the tail of the perturbation.
The planar observables are the no-reading complex ones. -/
def Join2D (C₀ α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ η₀ : ℝ, 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw δμ : ℝ, 1000 * w ≤ Cw ∧ 0 < δμ ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ R : ℝ in atTop,
      ∀ (J : ℝ), 0 < J → R = polaronR .d2 (4/J) →
      ∀ Z : Perturbation .d2, Z.Admissible J C₀ ε₀ → ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ →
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
      ∀ (m p_L ε : ℝ), |R ^ 2 * m - kappaConst .d2| ≤ δμ → p_L ≤ 1 / w ^ 2 → 0 ≤ ε → ε ≤ 1 →
      ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
      MinimumAt (L := L) Z aZ R m p_L g →
      ∀ (n n' : ℕ) (ψ : Recorded .d2 L n) (φ : Recorded .d2 L n'),
        surfaceRecorded Z aZ R m Finset.univ g φ ≤
          (-p_L + ε) * vol .d2 R (Finset.univ : Region .d2 L) →
        let Ψ := ψ.waves g
        let Φ := φ.waves g
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := Planar.gamma p p₁ l l₁ q W K τ η C₂ Ψ;
        (-p_L) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * Planar.ref p l q K τ η Φ true + Cw * Planar.ref p l q K τ η Φ false +
            Cw * Planar.refExcess p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, Planar.measured p l K τ η Ψ (enlarged .d2 L q Q) true) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (fun I => surfaceRecorded Z aZ R m I g ψ)

/-- Proposition 4.1 in dimension three. The surface distribution, chemical
potential and the actual minimum are specified before the two states. -/
def Join3D (C₀ : ℝ) : Prop :=
  ∃ C₂₀ : ℝ, 1 ≤ C₂₀ ∧ ∀ C₂ ≥ C₂₀, ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ w ≥ C₁,
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
    ∃ Cw δμ ρ : ℝ, 1000*w ≤ Cw ∧ 0 < δμ ∧ 0 < ρ ∧ ρ ≤ 1/2 ∧
    ∀ (τ : ℝ) (hτ : 0 < τ), ∀ S : ℝ, Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ R : ℝ in atTop,
    ∀ J : ℝ, 0 < J → R = polaronR .d3 (4/J) →
    ∀ Z : Perturbation .d3, Z.Admissible J C₀ ε₀ → ∀ aZ : ℝ, Spin.ExchangeLimit Z J aZ →
    let l := Exterior.side R
    ∀ (q : ℕ) (hq : 2 ≤ q), CorrectPeriod R ρ q → (q:ℝ)/R ∈ Set.Icc Cw S →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ K : Cells .d3 L R w, K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p] (hp : CellParams L p l) (hl : 2*l ≤ L),
    ∀ O : Region .d3 L, (∃ T ⊆ corners .d3 L q, O = T.biUnion (cube q)) →
    let π := Exterior.law hq p l O
    SurfaceLaw .d3 R w 10 q O π →
    ∀ m pL ε : ℝ, |R^2*m-kappaConst .d3| ≤ δμ → pL ≤ 1/w^2 → 0 ≤ ε → ε ≤ 1 →
    ∀ g : TJConf (V .d3 L) → ℝ, IsLocalGauge (torusGraph 3 L) g →
    ∀ u : V .d3 L → Occupation .d3 L → ℝ, (∀ t, Spin.shiftSigns (d := .d3) t (u t)) →
    MinimumAt (L := L) Z aZ R m pL g →
    ∀ F : Cubic.Selection L p l, Cubic.Covers F q O →
    ∀ (n n' : ℕ) (ψ : Recorded .d3 L n) (φ : Recorded .d3 L n'),
      surfaceRecorded Z aZ R m Finset.univ g φ ≤ (-pL+ε)*vol .d3 R (Finset.univ : Region .d3 L) →
    let s := (q:ℝ)/R
    let QO := surfaceCubes .d3 q O
    let f := ψ.waves g
    let v := fun Q => Cubic.readMeanC hp hl hq O F K hτ η f (enlarged .d3 L q Q)
    let γ := fun Q => v Q false + max 0 (R^2 * (∑ i, kinetic .d3 (enlarged .d3 L q Q) (f i)) - C₂*s^3)
    let ν := Cubic.meanRef hp hl hq O K hτ η g u φ;
    (-pL) * π.mean (vol .d3 R) - ε * vol .d3 R (Finset.univ : Region .d3 L) -
      (C₁/w + C₁*ν true + Cw*ν false) * s^2 * QO.card -
      C₁/s * (∑ Q ∈ QO, v Q true) - Cw/s * (∑ Q ∈ QO, min (γ Q) (s^3)) ≤
      π.mean (fun I => surfaceRecorded Z aZ R m I g ψ)

/-- Combined target with physical ranges fixed before the estimates.
The cubic kinetic term uses Q plus its nearest neighbors, as in Part II
of [J]. The planar observable retains 5Q as in [K]. -/
def JoiningLaw : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → Join3D C₀ ∧
    ∀ α c₀ : ℝ, alphaMin2D ≤ α → α < alphaMax2D → 0 < c₀ → c₀ ≤ 1/100 →
      Join2D C₀ α c₀

end FixedU
