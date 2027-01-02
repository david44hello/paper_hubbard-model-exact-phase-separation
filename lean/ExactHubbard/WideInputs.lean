-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideCharges
public import FixedU.PlanarRead
public import FixedU.RefReading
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

abbrev Placement (L q p l : ℕ) := ShiftDraw .d2 q × PartDraw .d2 L p l

def snap (O : Region .d2 L) (x : Placement L q p l) :=
  snappedBoundary p l O (shiftSite x.1) x.2

def strip (ς ζ R : ℝ) (kc : ℕ) (O : Region .d2 L) (Q : Sites .d2 L)
    (f : Family (Fin n) L) (x : Placement L q p l) :=
  R^2 * stripSum ς ζ R kc x.2 (snap O x) (cube q Q) f

def bad (K : Cells .d2 L R w) (θ : ℝ) (O : Region .d2 L) (Q : Sites .d2 L)
    (f : Family (Fin n) L) (x : Placement L q p l) :=
  drawBad p l q K θ x.2 (snap O x) f Q

def empty (K : Cells .d2 L R w) (θ : ℝ) (O : Region .d2 L) (Q : Sites .d2 L)
    (f : Family (Fin n) L) (x : Placement L q p l) :=
  drawEmpty p l q K θ x.2 (snap O x) f Q

/-- A cube in either of the two placements. The offset is applied to
the original square union before snapping to the partition. -/
def EitherSurface (R w : ℝ) (q : ℕ) (O : Region .d2 L) : Prop :=
  ∃ S ⊆ corners .d2 L q, O = S.biUnion (cube q) ∨
    O = Geometry.outerSet (gap R w) (S.biUnion (cube q))


def familyFive (R : ℝ) (q : ℕ) (f : Family (Fin n) L) (z : Sites .d2 L) :=
  ∑ i, cubeKineticC R q (fun x => f x i) z

def familyExcess (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (f : Family (Fin n) L) (z : Sites .d2 L) :=
  ∑ i, D_pos_physC p l q W R (fun x => f x i) z

def labelBad (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Family (Fin n) L) (z : Sites .d2 L) :=
  Planar.measured p l K τ η (fun i x => f x i) (enlarged .d2 L q z) false

def labelEmpty (p l q : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Family (Fin n) L) (z : Sites .d2 L) :=
  Planar.measured p l K τ η (fun i x => f x i) (enlarged .d2 L q z) true

def StripPrice (hq : 2 ≤ q) (p p₁ l l₁ kc : ℕ) [NeZero p] [NeZero p₁]
    (W : Window) (ς ζ R C : ℝ) (O : Region .d2 L) (Q : Sites .d2 L) (f : Family (Fin n) L) : Prop :=
  let s := (q:ℝ)/R
  (section8JointLaw2D hq p l).mean (strip ς ζ R kc O Q f) ≤
    C/s * ((ζ+ζ) * (familyFive R q f Q + occupation .d2 (Absorb.fiveCube .d2 L q Q) f) +
      ζ⁻¹ * familyExcess p₁ l₁ q W R f Q)

/-- The two-dimensional near-surface estimate of [10, Proposition 5.5]
at fixed upper base length, with the small remainder absorbed in ζ.
Both surfaces of the joining construction are included. -/
def TwoStrips (α c₀ : ℝ) : Prop :=
  ∃ ς C : ℝ, 0 < ς ∧ ς ≤ 1/4 ∧ 0 < C ∧
  ∀ w : ℝ, 24 ≤ w →
  let ζ := c₀/w
  ∀ n : ℕ, 1 ≤ n → 1 ≤ ζ^6 * n →
  ∀ S : ℝ, 1000*w ≤ S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let l₁ := largeCellSide2D R c₀ w
    ∀ (s₀ q kc : ℕ) (hq : 2 ≤ q), 1000*w ≤ (q:ℝ)/R → ζ⁻¹ ≤ (q:ℝ)/R → (q:ℝ)/R ≤ S →
      ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) → ((2^kc:ℕ):ℝ) ≤ ς*ζ*R → 2^kc ∣ q →
    ∀ W : Window, W.n = n → W.s = s₀ → W.α = α → W.δ = 1/16 →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → Eq31Pointwise (1/10) R n s₀ L →
    ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ O : Region .d2 L, EitherSurface R w q O →
    ∀ Q ∈ corners .d2 L q, ∀ {n : ℕ} (f : Family (Fin n) L), nsq f = 1 →
      StripPrice hq p p₁ l l₁ kc W ς ζ R C O Q f


def LabelPrice (hq : 2 ≤ q) (p l : ℕ) [NeZero p] (K : Cells .d2 L R w)
    (τ η θ E F G : ℝ) (O : Region .d2 L) (Q : Sites .d2 L) (f : Family (Fin n) L) : Prop :=
  let s := (q:ℝ)/R
  let π := section8JointLaw2D hq p l
  let β := labelBad p l q K τ η f Q
  let v := labelEmpty p l q K τ η f Q
  π.mean (bad K θ O Q f) ≤ F/s*β ∧ π.mean (empty K θ O Q f) ≤ E/s*v + G/s*β

/-- The small-cell conditional-label comparison on the two placements.
Only the coefficient of the empty volume must be uniform in the width. -/
def LabelEstimate : Prop :=
  ∃ E : ℝ, 0 ≤ E ∧
  ∀ w : ℝ, 24 ≤ w → ∀ θ : ℝ, 0 < θ → 2*θ < rhoStarConst .d2 →
  ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
  ∃ F G : ℝ, 0 ≤ F ∧ 0 ≤ G ∧
  ∀ {L p q l : ℕ} [NeZero L] [NeZero p] {R τ : ℝ} (hq : 2 ≤ q),
    0 < τ → 2 ≤ R → (l:ℝ) ≤ R → 1000*w ≤ (q:ℝ)/R → 5*q ≤ L → q ∣ L →
    CellParams L p l → ∀ K : Cells .d2 L R w, K.k ∣ q → K.offset = 0 →
    ∀ O : Region .d2 L, EitherSurface R w q O → (∀ x : Placement L q p l, (snap O x).Nonempty) →
    ∀ Q ∈ corners .d2 L q, ∀ {n : ℕ} (f : Family (Fin n) L), nsq f = 1 → LabelPrice hq p l K τ η θ E F G O Q f

lemma nonneg_bad (K : Cells .d2 L R w) (θ : ℝ) (O : Region .d2 L)
    (Q : Sites .d2 L) (f : Family (Fin n) L) (x : Placement L q p l) :
    0 ≤ bad K θ O Q f x := by
  unfold bad drawBad
  split
  · exact HotCubes.cubeB_nonneg _ (fun _ => nsqSide_nonneg _) _ _ _ _ _ _
  · exact le_rfl


end PlanarCost

end ExactHubbard.Coherent
