-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeasuredChannel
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

open Join Leaf Restore
variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ} {I J : SetOfSites d L}
    {f : Ensemble d L}

lemma edge_of_step {x y : V d L} (hy : y ∉ I)
    (ha : (torusGraph d.toNat L).Adj x y) (hx : x ∈ I) :
    x ∈ edgeLayer (d := d) I :=
  Finset.mem_filter.mpr ⟨hx,y,hy,Or.inl ha⟩

lemma edge_of_two {x y z : V d L} (hy : y ∉ I)
    (h₁ : (torusGraph d.toNat L).Adj x z) (h₂ : (torusGraph d.toNat L).Adj z y) (hx : x ∈ I) :
    x ∈ edgeLayer (d := d) I :=
  Finset.mem_filter.mpr ⟨hx,y,hy,Or.inr ⟨z,h₁,h₂⟩⟩

lemma expand_edge (I : SetOfSites d L) {C : SetOfSites d L} (hc : C ⊆ Iᶜ)
    {x : V d L} (hx : x ∈ expandTwo (d := d) C) (hi : x ∈ I) :
    x ∈ edgeLayer (d := d) I := by
  obtain ⟨y,hy,ht⟩ := Finset.mem_biUnion.mp hx
  have hn := Finset.mem_compl.mp (hc hy)
  rw [twoStep,Finset.mem_insert,Finset.mem_union] at ht
  rcases ht with rfl|h|h
  · contradiction
  · exact edge_of_step hn (by simpa using (show (torusGraph d.toNat L).Adj y x by simpa using h).symm) hi
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp h
  exact edge_of_two hn (show (torusGraph d.toNat L).Adj z x by simpa using hx).symm
    (show (torusGraph d.toNat L).Adj y z by simpa using hz).symm hi

def edgeD (I J : SetOfSites d L) : Op d L :=
  localDoublons (edgeLayer (d := d) I) + localDoublons (edgeLayer (d := d) J)

lemma edge_count (h : Disjoint I J) (hd : ∀ x ∉ I ∪ J, f.avg (doubleOp x) = 0) :
    f.avg (localDoublons (expandTwo (d := d) (I ∪ J)ᶜ)) ≤ f.avg (edgeD (d := d) I J) := by
  let S := edgeLayer (d := d) I ∪ edgeLayer (d := d) J
  let C := (I ∪ J)ᶜ
  have hdis : Disjoint (edgeLayer (d := d) I) (edgeLayer (d := d) J) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) h
  have hf : expandTwo (d := d) C ⊆ S ∪ C := by
    intro x hx
    by_cases hz : x ∈ I ∪ J
    · apply Finset.mem_union_left
      rcases Finset.mem_union.mp hz with hi|hj
      · exact Finset.mem_union_left _ (expand_edge I
          (Finset.compl_subset_compl.mpr Finset.subset_union_left) hx hi)
      exact Finset.mem_union_right _ (expand_edge J
        (Finset.compl_subset_compl.mpr Finset.subset_union_right) hx hj)
    exact Finset.mem_union_right _ (Finset.mem_compl.mpr hz)
  apply (Layout.D_subset f hf).trans
  simp only [edgeD,localDoublons,avg_sum,← Finset.sum_union hdis]
  have he : (∑ x ∈ S, f.avg (doubleOp x)) = ∑ x ∈ S ∪ C, f.avg (doubleOp x) := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro x hx hn
    exact hd x (Finset.mem_compl.mp ((Finset.mem_union.mp hx).resolve_left hn))
  exact he.ge

lemma projected_layer {n : ℕ} (hu : 4 ≤ U) (hl : 3 ≤ L) (h : Disjoint I J)
    (hd : ∀ x ∉ I ∪ J, f.avg (doubleOp x) = 0)
    {r : Recorded d L n} (hr : f.RecordedBy r) (a μ : ℝ) :
    let T := layerTest (d := d) U a μ (I ∪ J)ᶜ
    f.avg T ≤ (projectedEnsemble r).avg T +
      272 * (d.toNat:ℝ) * polaronR d U ^ 2 * f.avg (edgeD (d := d) I J) := by
  intro T
  have hc := before_recording hu hl hr (Finset.Subset.refl (expandTwo (d := d) (I ∪ J)ᶜ))
  have he := mul_le_mul_of_nonneg_left (edge_count h hd)
    (show 0 ≤ 272 * (d.toNat:ℝ) * polaronR d U ^ 2 by positivity)
  simp only [T,layer_avg,layerEnergy,localVacancies,avg_sum,vacancy_eq hr]
  linarith only [hc,he]

end ExactHubbard.Coherent
