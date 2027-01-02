-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LayerEnergy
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
variable {d : Dim} {L : ℕ} [NeZero L] {I B : Region d L}

def fringe (A : Region d L) :=
  (boundary d L A).biUnion fun e => insert e.2 ((torusGraph d.toNat L).neighborFinset e.2)

theorem expandTwo_subset (A : Region d L) :
    expandTwo (d := d) A ⊆ A ∪ fringe (d := d) A := by
  intro x hx
  by_cases ha : x ∈ A
  · exact Finset.mem_union_left _ ha
  apply Finset.mem_union_right
  obtain ⟨y,hy,hxy⟩ := Finset.mem_biUnion.mp hx
  have he {u v : V d L} (hu : u ∈ A) (hv : v ∉ A) (hadj : (torusGraph d.toNat L).Adj u v) :
      (u,v) ∈ boundary d L A := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hu,Finset.mem_compl.mpr hv⟩,hadj⟩
  rcases Finset.mem_insert.mp hxy with rfl|h
  · exact (ha hy).elim
  rcases Finset.mem_union.mp h with h|h
  · exact Finset.mem_biUnion.mpr ⟨(y,x),he hy ha (by simpa using h),Finset.mem_insert_self _ _⟩
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp h
  by_cases hz' : z ∈ A
  · exact Finset.mem_biUnion.mpr ⟨(z,x),he hz' ha (by simpa using hx),Finset.mem_insert_self _ _⟩
  exact Finset.mem_biUnion.mpr ⟨(y,z),he hy hz' (by simpa using hz),Finset.mem_insert_of_mem hx⟩

lemma fringe_size (A : Region d L) :
    (fringe (d := d) A).card ≤ (2*d.toNat+1) * (boundary d L A).card := by
  apply Finset.card_biUnion_le.trans
  refine (Finset.sum_le_sum (g := fun _ => 2*d.toNat+1) fun e _ =>
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (torus_degree_cap d L e.2) 1)).trans_eq ?_
  rw [Finset.sum_const,smul_eq_mul,mul_comm]

lemma layer_boundary (I B : Region d L) :
    (boundary d L (I ∪ B)ᶜ).card ≤ (boundary d L I).card + (boundary d L B).card := by
  rw [boundary_compl]
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro e h
  simp only [boundary,Finset.mem_filter,Finset.mem_product,Finset.mem_compl,Finset.mem_union] at *
  tauto

lemma at_most_one (Ξ : Ensemble d L) (x : V d L) : count Ξ x ≤ 1 := by
  rw [count,Ensemble.avg,← Ξ.unit]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [expect,PiLp.inner_apply,Complex.re_sum,EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [defect_apply (d := d)]
  split
  · rw [inner_zero_right]; exact sq_nonneg _
  rw [inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma extra_edges (Ξ : Ensemble d L) (A : SetOfSites d L) :
    ∑ x ∈ expandTwo (d := d) A, count Ξ x ≤
      (∑ x ∈ A, count Ξ x) + (fringe (d := d) A).card := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (expandTwo_subset (d := d) A)
    (f := count Ξ) (fun _ _ _ => count_nonneg _ _)
  have h₁ := Finset.sum_union_inter (s₁ := A) (s₂ := fringe (d := d) A) (f := count Ξ)
  have h₂ : 0 ≤ ∑ x ∈ A ∩ fringe (d := d) A, count Ξ x :=
    Finset.sum_nonneg fun _ _ => count_nonneg _ _
  have h₃ := Finset.sum_le_sum (s := fringe (d := d) A) fun x _ => at_most_one Ξ x
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at h₃
  linarith only [h,h₁,h₂,h₃]

def edgeSize (I B : Region d L) :=
  ((2*d.toNat+1:ℕ):ℝ) * ((boundary d L I).card + ((boundary d L B).card:ℝ))

lemma layer_count (Ξ : Ensemble d L) (hc : ∀ x ∉ I ∪ B, Ξ.avg (doubleOp x) = 0) :
    ∑ x ∈ expandTwo (d := d) (I ∪ B)ᶜ, count Ξ x ≤
      Ξ.avg (localVacancies (I ∪ B)ᶜ) + edgeSize (d := d) I B := by
  apply (extra_edges Ξ _).trans
  rw [localVacancies,avg_sum]
  refine add_le_add (le_of_eq (Finset.sum_congr rfl fun x hx => ?_)) ?_
  · rw [count_eq,hc x (Finset.mem_compl.mp hx),add_zero]
  · unfold edgeSize
    exact_mod_cast (fringe_size (d := d) (I ∪ B)ᶜ).trans
      (Nat.mul_le_mul_left _ (layer_boundary (d := d) I B))

end ExactHubbard.Coherent
