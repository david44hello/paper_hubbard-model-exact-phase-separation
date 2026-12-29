-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectionBound
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join
variable {L : ℕ} [NeZero L] {I A : SetOfSites d L} {U C₀ ε : ℝ} {Z : Interaction d}

structure Gap (I A : SetOfSites d L) : Prop where
  disjoint : Disjoint I A
  space : ∀ x ∈ I, ∀ y ∈ A, ¬(torusGraph d.toNat L).Adj x y

namespace Gap
variable (h : Gap (d := d) I A)
include h

omit [NeZero L] in
lemma no_walk {S : SetOfSites d L} (hs : S ⊆ I ∪ A)
    {x y : ↥(S : Set (V d L))} (p : ((torusGraph d.toNat L).induce (S : Set (V d L))).Walk x y)
    (hx : x.val ∈ I) (hy : y.val ∉ I) : False := by
  induction p with
  | nil => exact hy hx
  | @cons x z y ha _ ih =>
    rcases Finset.mem_union.mp (hs z.property) with hz|hz
    · exact ih hz hy
    · exact h.space x hx z hz ha

lemma side (hA : Z.BoundsAt U C₀ ε L) {S : SetOfSites d L}
    (hs : S ⊆ I ∪ A) (hn : Z.term L S ≠ 0) : S ⊆ I ∨ S ⊆ A := by
  have hc : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected := by
    rw [Interaction.term,Pi.add_apply] at hn
    by_cases he : restrict Z.short L S = 0
    · exact (hA.2.1.1 S).1 fun ht => hn (by rw [he,ht,add_zero])
    · exact (hA.1.1 S).1 he
  by_contra hh
  obtain ⟨x,hx,hxa⟩ := Finset.not_subset.mp (not_or.mp hh).2
  obtain ⟨y,hy,hyi⟩ := Finset.not_subset.mp (not_or.mp hh).1
  obtain ⟨p,_⟩ := hc.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  exact h.no_walk hs p ((Finset.mem_union.mp (hs hx)).resolve_right hxa) hyi

lemma divide_terms (hA : Z.BoundsAt U C₀ ε L) (f : Ensemble d L) :
    (∑ S ∈ (Finset.univ : SetOfSites d L).powerset, internal f Z U S) =
      (∑ S ∈ I.powerset, internal f Z U S) + (∑ S ∈ A.powerset, internal f Z U S) +
        meeting f Z U (I ∪ A)ᶜ := by
  have he (T : SetOfSites d L) :
      T.powerset = Finset.univ.filter (fun S => S ⊆ T) := by ext; simp
  rw [show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp,
    he I,he A,Finset.sum_filter,Finset.sum_filter,meeting,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hz : Z.term L S = 0
  · simp [internal,hz,avg_zero]
  have hd : Disjoint S (I ∪ A)ᶜ ↔ S ⊆ I ∪ A := by
    simp only [Finset.disjoint_left,Finset.mem_compl,not_not,Finset.subset_iff]
  have hne : ¬ (S ⊆ I ∧ S ⊆ A) := by
    rintro ⟨hi,ha⟩
    have hs : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
      Finset.disjoint_left.mp h.disjoint (hi hx) (ha hx)
    exact hz (by rw [hs,Interaction.term,Pi.add_apply,hA.1.1.zero,hA.2.1.1.zero,add_zero])
  have hu : S ⊆ I ∪ A ↔ S ⊆ I ∨ S ⊆ A := ⟨fun hs => h.side hA hs hz,
    fun hh => hh.elim (fun hi => hi.trans Finset.subset_union_left)
      (fun ha => ha.trans Finset.subset_union_right)⟩
  by_cases hi : S ⊆ I <;> by_cases ha : S ⊆ A <;> simp_all only [
    ite_true,ite_false,or_true,true_or,false_or,zero_add,add_zero,and_self,not_true_eq_false]

lemma divide_links (f : Ensemble d L) (U : ℝ) :
    (∑ x, ∑ y, link f U x y) =
      (∑ x ∈ I, ∑ y ∈ I, link f U x y) + (∑ x ∈ A, ∑ y ∈ A, link f U x y) +
        incident f U (I ∪ A)ᶜ := by
  have he (B : SetOfSites d L) :
      (∑ x ∈ B, ∑ y ∈ B, link f U x y) =
        ∑ x, ∑ y, if x ∈ B ∧ y ∈ B then link f U x y else 0 := by
    have hf : Finset.univ.filter (· ∈ B) = B := by ext; simp
    conv_lhs => rw [← hf,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_filter]
    by_cases hx : x ∈ B <;> simp [hx]
  rw [he I,he A,incident]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases ha : (torusGraph d.toNat L).Adj x y
  · have h₁ : x ∈ I → x ∉ A := fun hx => Finset.disjoint_left.mp h.disjoint hx
    have h₂ : y ∈ I → y ∉ A := fun hy => Finset.disjoint_left.mp h.disjoint hy
    have h₃ : x ∈ I → y ∉ A := fun hx hy => h.space x hx y hy ha
    have h₄ : y ∈ I → x ∉ A := fun hy hx => h.space y hy x hx ha.symm
    simp only [Finset.mem_compl,Finset.mem_union]
    split_ifs <;> simp
    all_goals exfalso; tauto
  · simp [link,ha]

theorem three_regions (hA : Z.BoundsAt U C₀ ε L) (f : Ensemble d L)
    (a₀ μ : ℝ) (κ : V d L → ℝ) :
    f.energy Z U a₀ μ Finset.univ κ =
      f.energy Z U a₀ μ I κ + f.energy Z U a₀ μ A κ +
        regionEnergy f Z U a₀ μ κ (I ∪ A)ᶜ := by
  have ha := Finset.sum_add_sum_compl (I ∪ A) (atom f U a₀ μ κ)
  rw [Finset.sum_union h.disjoint] at ha
  rw [regional,regional,regional,regionEnergy,h.divide_terms hA,h.divide_links,← ha]
  ring

end Gap

end ExactHubbard.Restore
