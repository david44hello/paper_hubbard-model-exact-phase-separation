-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.Statements2D
public import WeakExchange.WallCorrelation
public import HubbardDoping.Spin.Angle
import Mathlib

/-!
# Bad walls: exact statements for a general cell map (`SquareTJ.Large31MeanDefs`)

The bound `(3.3)` of the paper is needed for the random cells `partCellOf P` and for the meshes of
`Large31Defs`. Both are covered by a map `cell` from the sites to an index set whose cells have at least
`l²` sites and a diameter of at most `2 l` (`CellShape`).

Differences to `(3.3)` in the print:
* The flipped sites are counted against a free number `t`, not against `κ² |D|`. With `t = κ² l` this is
  the rule of `Large31.WeakWall`. With `t = κ² l²` it is the rule of the paper.
* The bound holds for every partition. No mean over the translations is needed.
* The right side is written out: `(l⁴ / t + l² / κ²) k + n / (κ² l²) + K² l² n_χ`, in lattice units, where
  `K` is a Lipschitz constant of `χ`.

This file contains statements only. A `def ... : Prop` proves nothing.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Large31.Mean

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping (holeVec)
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators

variable {L : ℕ} [NeZero L] {ι : Type}

open Classical in
/-- The cells of the map `cell` have at least `l²` sites and a diameter of at most `2 l`. -/
structure CellShape (l : ℕ) (cell : Sites .d2 L → ι) : Prop where
  card_ge : ∀ x, l ^ 2 ≤ (Finset.univ.filter fun z => cell z = cell x).card
  diam : ∀ x z, cell z = cell x → torusMaxDist x z ≤ 2 * l

/-- The cells `I`, `I'` contain no hole of `Y`, have at most `t` flipped sites, and nearly the same direction.
For `t = κ² l` this is `Large31.WeakWall`. -/
def WeakPair (t κ : ℝ) (cell : Sites .d2 L → ι) (Y : Finset (Sites .d2 L))
    (ω : ι → Label (Sites .d2 L)) (I I' : ι) : Prop :=
  (∀ z ∈ Y, cell z ≠ I ∧ cell z ≠ I') ∧ ((ω I).2.card : ℝ) ≤ t ∧ ((ω I').2.card : ℝ) ≤ t ∧
    angle (dirVec (ω I).1) (dirVec (ω I').1) ≤ κ ^ 2

/-- The cell of `x` is not regular, or one of its walls is not of weak type: within `2 l` of `x` there is a pair
of equal or neighboring sites whose cells are not a weak pair. -/
def BadAt (l : ℕ) (t κ : ℝ) (cell : Sites .d2 L → ι) (Y : Finset (Sites .d2 L))
    (ω : ι → Label (Sites .d2 L)) (x : Sites .d2 L) : Prop :=
  ∃ z z', torusMaxDist x z ≤ 2 * l ∧ torusMaxDist z z' ≤ 1 ∧ ¬WeakPair t κ cell Y ω (cell z) (cell z')

/-- The one-hole function `g(Y; x)` of a complex wave, with the background holes `Y`. -/
def holeAmp (f : Statements2D.ComplexWave .d2 L) (Y : Finset (Sites .d2 L)) (x : Sites .d2 L) : Cfg (Sites .d2 L) → ℂ :=
  amp (stdSign (Sites .d2 L)).sgn (holeVec f) Y x

open Classical in
/-- The weight of the holes at bad places, `W_nw + W_irr` in the paper, with the cut-off `χ`. -/
def badWt [Fintype ι] [DecidableEq ι] (l : ℕ) (t κ : ℝ) (cell : Sites .d2 L → ι) (χ : Sites .d2 L → ℝ) (f : Statements2D.ComplexWave .d2 L) : ℝ :=
  ∑ Y : Finset (Sites .d2 L), ∑ x : Sites .d2 L, χ x ^ 2 *
    ∫ ω, (if BadAt l t κ cell Y ω x then ‖ampl cell (insert x Y) ω (holeAmp f Y x)‖ ^ 2 else 0)
      ∂allMeasure (Sites .d2 L) ι

/-- The kinetic energy of `χ f` in lattice units. -/
def kinWt (χ : Sites .d2 L → ℝ) (f : Statements2D.ComplexWave .d2 L) : ℝ :=
  ∑ e ∈ bonds .d2 L Finset.univ, Outside.weightedOrdCost (stdSign _) χ e.1 e.2 f

/-- The number of holes with the weight `χ²`. -/
def occWt (χ : Sites .d2 L → ℝ) (f : Statements2D.ComplexWave .d2 L) : ℝ := ∑ x, χ x ^ 2 * Exclusion.siteWt f x

/-- The weight of the holes `x` with another hole within `b`, with the cut-off `χ`. -/
def closeWt (b : ℕ) (χ : Sites .d2 L → ℝ) (f : Statements2D.ComplexWave .d2 L) : ℝ :=
  ∑ x, χ x ^ 2 * Crude.closeHoleWt .d2 b x f

/-- Two holes near each other, with a Lipschitz cut-off (the crowded part of `(3.2)` and `(3.3)`). -/
def CloseBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (l L : ℕ) [NeZero L], 2 ≤ l → 4000 * l ≤ L →
    ∀ (χ : Sites .d2 L → ℝ), (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (K : ℝ), 0 ≤ K → (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K) →
    ∀ (f : Statements2D.ComplexWave .d2 L), closeWt (5 * l) χ f ≤ C * (l : ℝ) ^ 2 *
      (kinWt χ f + K ^ 2 * occupation .d2
        (thicken .d2 (200 * (l : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f)

/-- **Equation `(3.3)`, up to the close holes**: for every cell map and without a condition on `χ`. -/
def BadWallCore : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (l L : ℕ) [NeZero L], 2 ≤ l → 4000 * l ≤ L →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (cell : Sites .d2 L → ι), CellShape l cell →
    ∀ (t κ : ℝ), 0 < t → 0 < κ → ∀ (χ : Sites .d2 L → ℝ), (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (f : Statements2D.ComplexWave .d2 L), badWt l t κ cell χ f ≤ closeWt (5 * l) χ f +
      C * (((l : ℝ) ^ 4 / t + (l : ℝ) ^ 2 / κ ^ 2) * kinWt χ f + occWt χ f / (κ ^ 2 * (l : ℝ) ^ 2))

/-- **Equation `(3.3)`** for one partition, with a Lipschitz cut-off. -/
def BadWallBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (l L : ℕ) [NeZero L], 2 ≤ l → 4000 * l ≤ L →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (cell : Sites .d2 L → ι), CellShape l cell →
    ∀ (t κ : ℝ), 0 < t → 0 < κ → κ ≤ 1 →
    ∀ (χ : Sites .d2 L → ℝ), (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) →
    ∀ (K : ℝ), 0 ≤ K → (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ K) →
    ∀ (f : Statements2D.ComplexWave .d2 L), badWt l t κ cell χ f ≤
      C * (((l : ℝ) ^ 4 / t + (l : ℝ) ^ 2 / κ ^ 2) * kinWt χ f + occWt χ f / (κ ^ 2 * (l : ℝ) ^ 2) +
        K ^ 2 * (l : ℝ) ^ 2 * occupation .d2
          (thicken .d2 (200 * (l : ℝ)) (Finset.univ.filter fun x => χ x ≠ 0)) f)

end SquareTJ.Large31.Mean
