-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideInputs
public import ExactHubbard.PlainFull
public import FixedU.RefTiling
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

lemma region_tile (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0)
    (hd : q ∣ L) {X : Region .d2 L} (hs : X ⊆ corners .d2 L q) (u : Sites .d2 L → ℝ) :
    (∑ t ∈ X, ∑ a ∈ K.inside (cube q t), u a) =
    ∑ a ∈ K.inside (X.biUnion (cube q)), u a := by
  have hsub (x) (hx : x ∈ X) := hs hx
  have hh (y) (_hy : y ∈ K.origins) : y ∈ K.box y := Whitney.self_mem_cube K.pos y
  have hdis : (X : Set (Sites .d2 L)).PairwiseDisjoint (fun t => K.inside (cube q t)) := by
    intro t ht t' ht' hne
    change Disjoint (K.inside (cube q t)) (K.inside (cube q t'))
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨hmem,h₁⟩ := Finset.mem_filter.mp hy
    have h₂ := (Finset.mem_filter.mp hy').2
    exact hne ((Whitney.eq_cornerOf_of_mem_cube hd (hsub t ht) (h₁ (hh y hmem))).trans
      (Whitney.eq_cornerOf_of_mem_cube hd (hsub t' ht') (h₂ (hh y hmem))).symm)
  rw [← Finset.sum_biUnion hdis]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext y
  rw [Cells.inside,Finset.mem_filter,Finset.mem_biUnion]
  constructor
  · rintro ⟨t,ht,hy⟩
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hy
    exact ⟨hm,hb.trans (Finset.subset_biUnion_of_mem (cube q) ht)⟩
  · rintro ⟨hm,hb⟩
    obtain ⟨t,ht,hy⟩ := Finset.mem_biUnion.mp (hb (hh y hm))
    exact ⟨t,ht,Finset.mem_filter.mpr ⟨hm,RefCells.box_subset_cube_of_meets K hk ho hd hm (hsub t ht)
      ⟨y,Finset.mem_inter.mpr ⟨hh y hm,hy⟩⟩⟩⟩


def measureOn (p l : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (j : Bool) (f : Family (Fin n) L) (Y : Region .d2 L) :=
  Planar.measured p l K τ η (fun i x => f x i) Y j

lemma measured_tile (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0)
    (hd : q ∣ L) {X : Region .d2 L} (hs : X ⊆ corners .d2 L q)
    (p l : ℕ) [NeZero p] (τ η : ℝ) (j : Bool) (f : Family (Fin n) L) :
    (∑ z ∈ X, measureOn p l K τ η j f (cube q z)) =
      measureOn p l K τ η j f (X.biUnion (cube q)) := by
  let π := uniformLaw (PartDraw .d2 L p l)
  let G := fun (P : PartDraw .d2 L p l) (z : Sites .d2 L) =>
    if j then vol .d2 R (K.box z) * emptyAt K τ (2*η) P f z else badAt K τ (2*η) P f z
  have h (Y) : measureOn p l K τ η j f Y = π.mean (fun P => ∑ z ∈ K.inside Y, G P z) := by
    unfold measureOn Planar.measured Planar.labelMean
    refine congrArg π.mean (funext fun P => ?_)
    cases j
    · exact (sum_bad K τ (2*η) P f Y).symm
    · exact (sum_empty K τ (2*η) P f Y).symm
  simp_rw [h]
  rw [← Law.mean_sum]
  exact congrArg π.mean (funext fun P => region_tile K hk ho hd hs (G P))

end PlanarCost

end ExactHubbard.Coherent
