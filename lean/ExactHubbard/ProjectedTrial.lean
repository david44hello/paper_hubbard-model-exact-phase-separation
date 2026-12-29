-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerRecord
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

open Join Leaf Restore MeasureTheory
variable {d : Dim} {L : ℕ} [NeZero L] {U a₀ μ p C₀ ε B : ℝ} {Z : Interaction d}
    {I J : SetOfSites d L} {f f' : Ensemble d L}
    {Ω ι : Type} [Fintype ι] [MeasurableSpace Ω] {ν : Measure Ω}
    {F : Ω → ι → Vec d L}

lemma local_edge (I : SetOfSites d L) :
    LocalOn I (localDoublons (edgeLayer (d := d) I)) :=
  .finset_sum _ _ fun _ hx => local_double (Finset.mem_filter.mp hx).1

lemma edge_mean (h₁ : Observes ν I f F) (h₂ : Observes ν J f' F) :
    Integrable (fun z => tested (d := d) (edgeD (d := d) I J) (F z)) ν ∧
    (∫ z, tested (d := d) (edgeD (d := d) I J) (F z) ∂ν) =
      f.avg (localDoublons (edgeLayer (d := d) I)) + f'.avg (localDoublons (edgeLayer (d := d) J)) := by
  obtain ⟨hi,hi'⟩ := h₁ _ (local_edge I)
  obtain ⟨hj,hj'⟩ := h₂ _ (local_edge J)
  have he (z : Ω) : tested (d := d) (edgeD (d := d) I J) (F z) =
      tested (d := d) (localDoublons (edgeLayer (d := d) I)) (F z) +
      tested (d := d) (localDoublons (edgeLayer (d := d) J)) (F z) := by
    simp only [tested,edgeD,Spin.expect_add,Finset.sum_add_distrib]
  simp_rw [he]
  exact ⟨hi.add hj,by rw [integral_add hi hj,hi',hj']⟩

def projectedCost (I J : SetOfSites d L) (U μ : ℝ) (v : ι → Vec d L) :=
  let T := layerTest (d := d) U (exchangeDensity d.toNat) μ (I ∪ J)ᶜ
  ∑ i, ∑ D ∈ J.powerset, ∑ E ∈ I.powerset,
    expect T (erase (d := d) I E (erase (d := d) J D (v i)))

def chargeEdge (U : ℝ) (f : Ensemble d L) (I : SetOfSites d L) :=
  272 * (d.toNat:ℝ) * polaronR d U ^ 2 * f.avg (localDoublons (edgeLayer (d := d) I))

theorem projected_trial (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (hg : Gap (d := d) I J) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (h₁ : Observes ν I f F) (h₂ : Observes ν J f' F)
    (hd : ∀ z i, ∀ x ∉ I ∪ J, doubleOp x (F z i) = 0)
    {b : Ω → ℝ} (hb : Integrable b ν)
    (hcap : ∀ᵐ z ∂ν, projectedCost I J U (reducedSlope d U μ C₀) (F z) ≤ b z) :
    margin (d := d) U p C₀ ε κ I J ≤
      f.energy Z U a₀ μ I κ + chargeEdge U f I +
      (f'.energy Z U a₀ μ J 0 + chargeEdge U f' J) + ∫ z, b z ∂ν := by
  obtain ⟨hi,he⟩ := edge_mean h₁ h₂
  let K := 272 * (d.toNat:ℝ) * polaronR d U ^ 2
  have hx := observed_trial h hl ha hg κ hk h₁ h₂ hd (hb.add (hi.const_mul K))
    (hcap.mono (fun z hz => (projection_sum (by linarith only [h.large] : 4 ≤ U) h.size
      hg.disjoint (F z) (hd z) (exchangeDensity d.toNat) (reducedSlope d U μ C₀)).trans
        (add_le_add_left hz _)))
  simp only [Pi.add_apply] at hx
  rw [integral_add hb (hi.const_mul K),integral_const_mul,he] at hx
  unfold K at hx
  unfold chargeEdge
  linarith only [hx]

end ExactHubbard.Coherent
