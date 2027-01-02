-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WidePhysical
public import FixedU.WideGeometry
public import SquareTJ.WideJoinLocalDefs2D
public import WeakExchange.ExteriorLengths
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
open MeasureTheory Join Restore Whitney HotCubes CrudeApply.Strip
open WeakExchange.Geometry WeakExchange.CellSurface
open WeakExchange.JointHotCut (Output areaCost wallCost nearHops hops)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.Wide.Hot
open HubbardTexture (sq2)
open scoped ComplexOrder
open SquareTJ.Wide.Local SquareTJ.Wide.SingleLocal SquareTJ.WideStrip2D

section Definitions
variable {L : ℕ} [NeZero L] {κ : Type} [Fintype κ]
abbrev Family (κ : Type) [Fintype κ] (L : ℕ) := TJConf (Sites .d2 L) → EuclideanSpace ℂ κ

def stripSum {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l)
    (I Y : Region .d2 L) (f : Family κ L) :=
  ∑ i, crudeQ2DC ς ζ R kc P I Y (fun x => f x i)

lemma stripSum_nn {p l : ℕ} [NeZero p] (ς ζ R : ℝ) (kc : ℕ) (P : PartDraw .d2 L p l)
    (I Y : Region .d2 L) (f : Family κ L) :
    0 ≤ stripSum ς ζ R kc P I Y f :=
  Finset.sum_nonneg fun _ _ => crudeQ2DC_nonneg _ _ _ _ _ _ _ _

/-- The conditions under which the exterior labels of a draw are defined. -/
def DrawOK (p l : ℕ) (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Family κ L) : Prop :=
  CellParams L p l ∧ 2 * l ≤ L ∧ I.Nonempty ∧
    (∀ J : CellIndex .d2 p, partCell P J ⊆ I ∨ partCell P J ⊆ Iᶜ) ∧ nsq f = 1

/-- The side without readings of the finite register of complex waves. -/
def drawSide {p l : ℕ} (P : PartDraw .d2 L p l) (I : Region .d2 L) (f : Family κ L)
    (h : DrawOK p l P I f) :=
  (exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).noRead 1
    h.2.2.2.2

/-- Expected charge `B(Q)` of the active cells that are bad for the exterior labels. -/
def drawBad {R w : ℝ} (p l q : ℕ) (K : Cells .d2 L R w) (θ : ℝ) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Family κ L) (Q : Sites .d2 L) : ℝ :=
  open Classical in
  if h : DrawOK p l P I f then
    HotCubes.cubeB (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
      (drawSide P I f h).mass K θ q I (drawSide P I f h).pair Q
  else 0

/-- Expected price `V(Q)` of the empty cells next to the two shells of the collar. -/
def drawEmpty {R w : ℝ} (p l q : ℕ) (K : Cells .d2 L R w) (θ : ℝ) (P : PartDraw .d2 L p l)
    (I : Region .d2 L) (f : Family κ L) (Q : Sites .d2 L) : ℝ :=
  open Classical in
  if h : DrawOK p l P I f then
    HotCubes.cubeV (readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw h.1 h.2.1 P h.2.2.1 h.2.2.2.1).family)
      (drawSide P I f h).mass K θ q I (drawSide P I f h).pair Q
  else 0

/-- Uncapped charge of one surface cube in the plane. -/
def coldCharge (s w c b Q B V : ℝ) : ℝ := c * Q + b * B + c * V + c / w * s

/-- Capped charge of one surface cube in the plane: `a s` replaces the strip and the bad cells if
the cube is hot. -/
def hotCharge (s w a c b Q B V : ℝ) : ℝ :=
  (if s < Q + B then a * s else c * Q + b * B) + c * V + c / w * s

/-- Total capped charge of a draw on the surface cubes. -/
def firstCharge {R w : ℝ} (p l q kc : ℕ) [NeZero p] (K : Cells .d2 L R w) (ς ζ θ a c b : ℝ)
    (P : PartDraw .d2 L p l) (O I : Region .d2 L) (f : Family κ L) : ℝ :=
  ∑ Q ∈ surfaceCubes .d2 q O, hotCharge ((q : ℝ) / R) w a c b
    (R ^ 2 * stripSum ς ζ R kc P I (cube q Q) f) (drawBad p l q K θ P I f Q)
    (drawEmpty p l q K θ P I f Q)

/-- Total uncapped charge of a draw on the surface cubes. -/
def secondCharge {R w : ℝ} (p l q kc : ℕ) [NeZero p] (K : Cells .d2 L R w) (ς ζ θ c b : ℝ)
    (P : PartDraw .d2 L p l) (O J : Region .d2 L) (g : Family κ L) : ℝ :=
  ∑ Q ∈ surfaceCubes .d2 q O, coldCharge ((q : ℝ) / R) w c b
    (R ^ 2 * stripSum ς ζ R kc P J (cube q Q) g) (drawBad p l q K θ P J g Q)
    (drawEmpty p l q K θ P J g Q)


end Definitions

lemma sum_hotCharge {α : Type} [DecidableEq α] {X H : Finset α} (hH : H ⊆ X) (Q B V : α → ℝ)
    {s w a c b aC N tA sh tH : ℝ} (hw : 0 < w) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hhot : ∀ z ∈ H, s < Q z + B z) (hcold : ∀ z ∈ X \ H, ¬ s < Q z + B z)
    (hQ : ∀ z, 0 ≤ Q z) (hV : ∀ z, 0 ≤ V z)
    (ha : aC + tH ≤ a) (hN : N ≤ c) (hA : tA ≤ c) (hsh : sh ≤ c) :
    aC * s * (H.card : ℝ) + N * (∑ z ∈ X \ H, Q z) +
        ((∑ z ∈ H, (tH * s + sh * V z)) + ∑ z ∈ X \ H, (tA / w * s + sh * V z + b * B z)) ≤
      ∑ z ∈ X, hotCharge s w a c b (Q z) (B z) (V z) := by
  have hcard : aC * s * (H.card : ℝ) = ∑ _z ∈ H, aC * s := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcard, Finset.mul_sum, add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.sum_sdiff hH, add_comm]
  refine add_le_add (Finset.sum_le_sum fun z hz => ?_) (Finset.sum_le_sum fun z hz => ?_)
  · rw [hotCharge, ite_eq_left (hhot z hz)]
    have h1 := mul_le_mul_of_nonneg_right ha hs
    have h2 := mul_le_mul_of_nonneg_right hsh (hV z)
    have h3 := mul_nonneg (div_nonneg hc hw.le) hs
    linarith only [h1, h2, h3]
  · rw [hotCharge, ite_eq_right (hcold z hz)]
    have h1 := mul_le_mul_of_nonneg_right hN (hQ z)
    have h2 := mul_le_mul_of_nonneg_right hsh (hV z)
    have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hw.le) hs
    linarith only [h1, h2, h3]

/-- Cold prices against the uncapped charge. -/
lemma sum_coldCharge {α : Type} (X : Finset α) (Q B V : α → ℝ) {s w c b tA sh : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) (hQ : ∀ z, 0 ≤ Q z) (hV : ∀ z, 0 ≤ V z)
    (hc : 1 ≤ c) (hA : tA ≤ c) (hsh : sh ≤ c) :
    ∑ z ∈ X, (Q z + (tA / w * s + sh * V z + b * B z)) ≤
      ∑ z ∈ X, coldCharge s w c b (Q z) (B z) (V z) := by
  refine Finset.sum_le_sum fun z _ => ?_
  have h1 := mul_le_mul_of_nonneg_right hc (hQ z)
  have h2 := mul_le_mul_of_nonneg_right hsh (hV z)
  have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hw.le) hs
  unfold coldCharge
  linarith only [h1, h2, h3]

open scoped Classical in
lemma mem_hotCubes_iff {L : ℕ} [NeZero L] (q : ℕ) (R : ℝ) (O : Region .d2 L)
    (Q B : Sites .d2 L → ℝ) (z : Sites .d2 L) :
    z ∈ hotCubes .d2 q R O Q B ↔
      z ∈ surfaceCubes .d2 q O ∧ (q : ℝ) / R < R ^ 2 * Q z + B z := by
  unfold hotCubes
  rw [Finset.mem_filter, isHotCube]
  simp [Dim.toNat]

/-! ### Lengths -/

/-- The small cells are longer than `w²` and much shorter than `R / w`. -/
lemma small_lengths {w : ℝ} (hw : 24 ≤ w) :
    ∀ᶠ R : ℝ in atTop, w ^ 2 ≤ (smallCellSide2D R : ℝ) ∧
      (2 * (smallCellSide2D R : ℝ) + 6) * w ≤ R := by
  have hw' : 0 < w := by linarith
  filter_upwards [eventually_ge_atTop (0 : ℝ), Exterior.root_grows.eventually_ge_atTop (w ^ 2)]
    with R hr ht
  let t := Exterior.root R
  have ht1 : 1 ≤ t := by unfold t; nlinarith
  have h1 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
  obtain ⟨hlo, hhi⟩ := Exterior.ceil_bounds ht1 9
  change (smallCellSide2D R : ℝ) ≤ 2 * t ^ 9 at hhi
  have ht9 : t ≤ t ^ 9 := by simpa using Exterior.power_drop ht1 (by decide : 1 ≤ 9)
  refine ⟨ht.trans (ht9.trans hlo), ?_⟩
  have ht10 : 10 * w ≤ t := by unfold t; nlinarith
  calc
    _ ≤ 10 * t ^ 9 * w := mul_le_mul_of_nonneg_right (by linarith only [hhi, h1]) hw'.le
    _ = t ^ 9 * (10 * w) := by ring
    _ ≤ t ^ 9 * t := mul_le_mul_of_nonneg_left ht10 (by linarith)
    _ = t ^ 10 := by ring
    _ ≤ t ^ 20 := Exterior.power_drop ht1 (by decide)
    _ = R := Exterior.root_pow hr

end PlanarCost

end ExactHubbard.Coherent
