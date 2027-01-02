-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CollarCharge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {t : Draw .d3 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ}
open FixedU.Marginal.Reference FixedU.Marginal.RefCells FullCharge
variable {C C₀ ς ζ : ℝ}

def leadingEdge (C₀ C₂ ς : ℝ) :=
  max (Cube.areaRate (Cube.hotRate .d3 C₀) (Cube.coldRate .d3) ς C₂)
    (Cube.coldRate .d3 * Cube.emptyRate .d3)

def sideCharge (C₀ w ς ζ η : ℝ) :=
  max 0 (Cube.defectRate (Cube.hotRate .d3 C₀) (Cube.coldRate .d3)
    (totalBadFactor .d3 w ς ζ 24) ς w η)

def referenceEdge (C ς : ℝ) :=
  |2 + stripRate ς C + totalAreaFactor .d3 24| + |11 * RefCells.emptyRate .d3 24|

lemma reference_edge {O : Region .d3 L} {q : ℕ}
    (hw : 0 < w) (hb : 0 ≤ b) (hr : 0 < R) :
    (1/w + stripRate ς C/w + areaCharge .d3 w b) * GlueAverage.area q R O ≤
      referenceEdge C ς * (1/w+b) * ((q:ℝ)/R)^(Dim.d3.toNat-1) * (collarBoundary .d3 q O).card := by
  let x := 2 + stripRate ς C + totalAreaFactor .d3 24
  let y := 11 * RefCells.emptyRate .d3 24
  have hx : x*(1/w) ≤ (|x|+|y|)*(1/w) :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (by positivity)
  have hy : y*b ≤ (|x|+|y|)*b :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hb
  have h : 1/w + stripRate ς C/w + areaCharge .d3 w b ≤ referenceEdge C ς * (1/w+b) := by
    rw [areaCharge,referenceEdge,mul_add _ (1/w)]
    exact le_trans (le_of_eq (show _ = x*(1/w) + y*b by unfold x y; ring)) (add_le_add hx hy)
  refine (mul_le_mul_of_nonneg_right h (GlueAverage.area_nonneg q hr O)).trans ?_
  rw [GlueAverage.area,mul_comm ((surfaceCubes .d3 q O).card:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Finset.card_le_card (surfaceCubes_subset_collarBoundary O))) (by unfold referenceEdge; positivity)

lemma fee_leading (C₀ C₂ ς : ℝ) : 0 ≤ leadingEdge C₀ C₂ ς :=
  le_trans (mul_nonneg (zero_le_one.trans Cube.coldRate_one)
    (by unfold Cube.emptyRate; positivity)) (le_max_right _ _)

theorem interface_price :
    ∃ B H : ℝ, 0 < B ∧ 0 < H ∧
    ∀ {L r p l n : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
      {F : Heat.Family (Fin n) .d3 L} {Y : Region .d3 L}
      {R w b μ η τ δ C C₀ C₂ ς ζ : ℝ} {D : Cells .d3 L R w} {W : Window}
      {T : SpinTable .d3 L} (hp : CellParams L p l) (hτ : 0 < τ),
    T.Realizes G hp hτ Y F D W μ δ η → G.BoundaryFull s r b R T →
    0 < R → 1 ≤ w → w ≤ 3*((G.q:ℝ)/R) → 0 ≤ b → 0 < η → 2*η ≤ b →
    let hv := validCellParams_iff_cellParams.mpr hp
    let β := recordBeta hv hτ G.q D η F
    let z := G.profile D W η C₂ F β T Y
    let A := leadingEdge C₀ C₂ ς
    interfaceCost C C₀ C₂ b w ς ζ η R G.q (G.dense s r) D hv hτ F ≤
      collarPayment .d3 ((G.q:ℝ)/R) w b (A*(1+B) + referenceEdge C ς)
        (A*H*3^Dim.d3.toNat + sideCharge C₀ w ς ζ η) (G.boundarySet s r) z := by
  obtain ⟨B,H,hB,hH,h⟩ := first_collar
  refine ⟨B,H,hB,hH,?_⟩
  intro L r p l n _ G s F Y R w b μ η τ δ C C₀ C₂ ς ζ D W T hp hτ hT hf
    hR hw hw3 hb hη he hv β z A
  have h₁ := h (C₂ := C₂) G hp hτ hT hf hR hw hw3 hb hη he (fee_leading C₀ C₂ ς)
    (le_max_left _ _) (le_max_right _ _)
    (mul_nonneg (zero_le_one.trans Cube.coldRate_one) (by unfold Cube.emptyRate; positivity))
    (le_max_right (0:ℝ) (Cube.defectRate (Cube.hotRate .d3 C₀) (Cube.coldRate .d3)
      (totalBadFactor .d3 w ς ζ 24) ς w η)) (le_max_left _ _)
  have h₂ := reference_edge (O := G.dense s r) (q := G.q) (ς := ς) (C := C)
    (zero_lt_one.trans_le hw) hb hR
  refine (add_le_add h₁ h₂).trans_eq ?_
  dsimp only [hv,β,z,A,collarPayment,sideCharge,boundarySet]
  ring

end ExactHubbard.Layout
