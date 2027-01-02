-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideParts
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


abbrev vectorSide := (exteriorBoxesOfPartDraw hp h2l P hi hpart).noRead 1 hf

def sideBonds (ς ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L)
    (ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family) :=
  let s := vectorSide hp h2l P hi hpart hf
  (∑ e ∈ nearSurfaceBonds .d2 L I Y (4 * ζ * R), nearPair s ω ς ζ R kc (fun _ => 1) e.1 e.2) +
    (∑ e ∈ boundaryBondsIn .d2 L I Y, crossPair s ω ς ζ R e)

set_option maxHeartbeats 2200000 in
theorem vector_bonds {ς : ℝ} (hς : 0 < ς) (hς1 : ς < 1) (ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L) :
    let ν := readMeasure I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family
    let B := sideBonds hp h2l P hi hpart hf ς ζ R kc Y
    Integrable B ν ∧ (∫ ω, B ω ∂ν) ≤ ∑ i, (crudeQ2D_iC ς ζ R kc P I Y (fun x => f x i) +
      crudeQ2D_iiC ς ζ R kc P I Y (fun x => f x i)) := by
  intro ν B
  let s := vectorSide hp h2l P hi hpart hf
  let A (i : κ) := fun ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family =>
    gradOn P ς ζ R kc I Y (fun x => f x i) (liftExtLabel hp h2l P hi hpart ω.2)
  let C (i : κ) := fun ω : ReadSpace I 1 ∅ ↥(exteriorBoxesOfPartDraw hp h2l P hi hpart).family =>
    bondsOn P ς ζ R kc I Y (fun x => f x i) (liftExtLabel hp h2l P hi hpart ω.2)
  have hA (i : κ) : Integrable (A i) ν ∧ (∫ ω, A i ω ∂ν) =
      crudeQ2D_iC ς ζ R kc P I Y (fun x => f x i) := by
    have h := SquareTJ.Wide.SingleNear.integral_read_lift hp h2l P hi hpart
      (gradOn_integrable P ς ζ R kc Y (fun x => f x i))
      (gradOn_eq_zero_of_leaves hp h2l P hpart ς ζ R kc Y (fun x => f x i))
    rw [SquareTJ.Wide.SingleNear.integral_gradOn] at h
    exact h
  have hC (i : κ) : Integrable (C i) ν ∧ (∫ ω, C i ω ∂ν) =
      crudeQ2D_iiC ς ζ R kc P I Y (fun x => f x i) := by
    have h := SquareTJ.Wide.SingleNear.integral_read_lift hp h2l P hi hpart
      (bondsOn_integrable P ς ζ R kc Y (fun x => f x i))
      (bondsOn_eq_zero_of_leaves hp h2l P hpart ς ζ R kc Y (fun x => f x i))
    rw [SquareTJ.Wide.SingleNear.integral_bondsOn] at h
    exact h
  have hint : Integrable (fun ω => ∑ i, (A i ω + C i ω)) ν :=
    integrable_finsetSum _ fun i _ => (hA i).1.add (hC i).1
  have hpt (ω) : B ω ≤ ∑ i, (A i ω + C i ω) := by
    rw [Finset.sum_add_distrib]
    exact add_le_add (vector_near_le hp h2l P hi hpart hf ς ζ R kc Y ω)
      (vector_cross_le hp h2l P hi hpart hf hς hς1 ζ R kc Y ω)
  have hmeas : Measurable B :=
    (Finset.measurable_sum _ fun e _ => SquareTJ.Wide.SingleNear.measurable_nearPair s ς ζ R kc e.1 e.2).add
      (Finset.measurable_sum _ fun e _ => SquareTJ.Wide.SingleNear.measurable_crossPair s ς ζ R e)
  have hnn (ω) : 0 ≤ B ω := add_nonneg
    (Finset.sum_nonneg fun _ _ => nearPair_nonneg s ω _ _ _)
    (Finset.sum_nonneg fun _ _ => crossPair_nonneg s ω _)
  have hB : Integrable B ν := hint.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω =>
    by rw [Real.norm_of_nonneg (hnn ω)]; exact hpt ω)
  refine ⟨hB,(integral_mono hB hint hpt).trans_eq ?_⟩
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (hA i).1 (hC i).1,(hA i).2,(hC i).2]
  · exact fun i _ => (hA i).1.add (hC i).1

end PlanarCost

end ExactHubbard.Coherent
