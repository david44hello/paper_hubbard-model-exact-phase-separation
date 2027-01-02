-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideEstimate
public import FixedU.WideLocal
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
open MeasureTheory WeakExchange.Whitney WeakExchange.Reading
open WeakExchange.CellSurface WeakExchange.Wall WeakExchange.Crude
open SquareTJ SquareTJ.Statements2D SquareTJ.SurfaceTexture SquareTJ.WideJoin2D SquareTJ.WideCells2D
open SquareTJ.WideStrip2D SquareTJ.WideStripZ SquareTJ.Wide.Near SquareTJ.Wide.SingleNear
open HubbardDoping.Spin (Label)
open scoped ComplexOrder

variable {L p l q kc : ℕ} [NeZero L] [NeZero p] {R w ς ζ : ℝ} {O I : Region .d2 L}
  (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
  (hi : I.Nonempty) (hpart : ∀ D : CellIndex .d2 p, partCell P D ⊆ I ∨ partCell P D ⊆ Iᶜ)
  {κ : Type} [Fintype κ] {f : Family κ L} (hf : nsq f = 1)

lemma vector_near_le (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L)
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family) :
    (∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R),
      nearPair ((exteriorBoxesOfPartDraw hp h2l P hi hpart).noRead 1 hf) ω ς ζ R kc (fun _ => 1) e.1 e.2) ≤
      ∑ i, gradOn P ς ζ R kc I Y (fun x => f x i) (liftExtLabel hp h2l P hi hpart ω.2) := by
  have hfock : ((exteriorBoxesOfPartDraw hp h2l P hi hpart).noRead 1 hf).f ω =
      partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hi hpart).index ω.2
        f := ExteriorBoxes.noRead_fock _ 1 _ ω
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    near_on_le hp h2l P hi hpart ς ζ R kc Y (fun x => f x i) ω.2)
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
  unfold nearPair
  rw [hfock]
  unfold wideExteriorPair
  simp only [Fin.sum_univ_one]
  rw [Finset.sum_comm]
  rfl

/-- At one label the surface bonds of a region are paid by the integrand of `crudeQ2D_iiC`. -/
lemma vector_cross_le {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L)
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family) :
    (∑ e ∈ boundaryBondsIn .d2 L I Y,
      crossPair ((exteriorBoxesOfPartDraw hp h2l P hi hpart).noRead 1 hf) ω ς ζ R e) ≤
      ∑ i, bondsOn P ς ζ R kc I Y (fun x => f x i) (liftExtLabel hp h2l P hi hpart ω.2) := by
  have hfock : ((exteriorBoxesOfPartDraw hp h2l P hi hpart).noRead 1 hf).f ω =
      partialLabelFock I (exteriorBoxesOfPartDraw hp h2l P hi hpart).index ω.2
        f := ExteriorBoxes.noRead_fock _ 1 _ ω
  have hχ := labelSpinor_eq_extCellSpinor hp h2l P hi hpart ω.2
  have hsum (i : κ) : bondsOn P ς ζ R kc I Y (fun x => f x i) (liftExtLabel hp h2l P hi hpart ω.2) =
      ∑ e ∈ boundaryBondsIn .d2 L I Y, ∑ Z, stripBond ς ζ R kc P I (fun x => f x i) (liftExtLabel hp h2l P hi hpart ω.2) e Z := Finset.sum_comm
  simp_rw [hsum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
  refine Finset.sum_le_sum fun e he => ?_
  have hb := (Finset.mem_filter.mp he).1
  have hm := Finset.mem_product.mp (Finset.mem_filter.mp hb).1
  have hspin : sideWideSpin ((exteriorBoxesOfPartDraw hp h2l P hi hpart).noRead 1 hf) ς ζ R ω e.2 =
      WideStripZ.stripSpin ς ζ R P I (liftExtLabel hp h2l P hi hpart ω.2) e.2 := by
    change canonicalDirSpinor (wideBlochDir Iᶜ (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hi hpart).index ω.2) e.2) = _
    rw [hχ]; rfl
  have hmult : sideWideMult ((exteriorBoxesOfPartDraw hp h2l P hi hpart).noRead 1 hf) ς ζ R ω e.2 =
      wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
        (extCellSpinor P I (liftExtLabel hp h2l P hi hpart ω.2)) e.2 := by
    change wideBoundaryMult Iᶜ (wideRadius2D ς ζ R I)
      (labelSpinor Iᶜ (exteriorBoxesOfPartDraw hp h2l P hi hpart).index ω.2) e.2 = _
    rw [hχ]
  unfold crossPair
  rw [dite_eq_left (show e.1 ∈ I ∧ e.2 ∈ Iᶜ from hm), hspin, hmult, hfock]
  exact Finset.sum_le_sum fun i _ =>
    strip_bond_le hp h2l P hi hpart hς hς1 ζ R kc (fun x => f x i) ω.2 hb hm.1 hm.2

end PlanarCost

end ExactHubbard.Coherent
