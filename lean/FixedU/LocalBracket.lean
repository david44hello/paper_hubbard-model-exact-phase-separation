-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BracketWeight
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {S T : SetOfSites d L} {X Y : Op d L}

lemma LocalOn.outside (h : LocalOn S X) : OutsideCommute S X := by
  induction h with
  | zero => exact .zero _
  | one => exact .one _
  | gen ha hb => exact .generator ha hb
  | add _ _ h k => exact h.add k
  | sub _ _ h k => exact h.sub k
  | neg _ h => exact h.neg
  | smul c _ h => exact h.smul c
  | mul _ _ h k => exact h.mul k

lemma LocalOn.electrons (h : LocalOn S X) : Commute X (localElectrons S) := by
  induction h with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | gen ha hb => exact commute_localElectrons_bilinear ha hb
  | add _ _ h k => exact h.add_left k
  | sub _ _ h k => exact h.sub_left k
  | neg _ h => exact h.neg_left
  | smul c _ h => exact h.smul_left c
  | mul _ _ h k => exact h.mul_left k

lemma LocalOn.disjoint (h : LocalOn S X) (hy : OutsideCommute T Y) (hd : Disjoint S T) :
    Commute X Y := by
  induction h with
  | zero => exact Commute.zero_left _
  | one => exact Commute.one_left _
  | @gen a b ha hb =>
    exact ((hy _ (Finset.disjoint_left.mp hd ha) a.2).2.mul_right
      (hy _ (Finset.disjoint_left.mp hd hb) b.2).1).symm
  | add _ _ h k => exact h.add_left k
  | sub _ _ h k => exact h.sub_left k
  | neg _ h => exact h.neg_left
  | smul c _ h => exact h.smul_left c
  | mul _ _ h k => exact h.mul_left k

namespace BeforeCut
variable {A B : Family d L}

/-- Local charge-neutral polynomials with connected support. -/
def SupportedFamily (A : Family d L) : Prop :=
  ∀ S, LocalOn S (A S) ∧ (A S ≠ 0 →
    ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected)

lemma SupportedFamily.locality (h : SupportedFamily A) : Local A :=
  fun S => ⟨(h S).2,(h S).1.outside,(h S).1.electrons⟩

lemma SupportedFamily.bracket (ha : SupportedFamily A) (hb : SupportedFamily B) :
    SupportedFamily (bracket A B) := by
  intro S
  constructor
  · refine LocalOn.finset_sum _ _ fun T _ => LocalOn.finset_sum _ _ fun F _ => ?_
    split
    · rename_i h
      have ht := (ha T).1.mono (show T ⊆ S by rw [← h.1]; exact Finset.subset_union_left)
      have hf := (hb F).1.mono (show F ⊆ S by rw [← h.1]; exact Finset.subset_union_right)
      exact (ht.mul hf).sub (hf.mul ht)
    · exact .zero
  · intro hn
    by_contra hc
    apply hn
    refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun F _ => ?_
    split
    · rename_i h
      by_cases ht : A T = 0
      · simp [ht]
      by_cases hf : B F = 0
      · simp [hf]
      obtain ⟨x,hx⟩ := h.2
      exfalso
      apply hc
      rw [← h.1,Finset.coe_union]
      exact SimpleGraph.induce_union_connected ((ha T).2 ht).preconnected ((hb F).2 hf).preconnected
        ⟨x,Finset.mem_inter.mp hx⟩
    · rfl

/-- The torus commutator of the two sums has exactly the intersection
formula. Only the first potential needs a polynomial representation. -/
theorem total_bracket (ha : ∀ S, LocalOn S (A S)) (hb : ∀ S, OutsideCommute S (B S)) :
    total (bracket A B) = total A * total B - total B * total A := by
  have hp (T F : SetOfSites d L) : atPair A B T F = A T * B F - B F * A T := by
    unfold atPair
    split
    · rfl
    · rename_i h
      exact (sub_eq_zero.mpr ((ha T).disjoint (hb F)
        (by by_contra hn; exact h (Finset.not_disjoint_iff_nonempty_inter.mp hn))).eq).symm
  unfold total
  simp_rw [bracket_pairs,hp]
  rw [Finset.sum_comm,Finset.sum_mul,Finset.mul_sum (a := ∑ x, B x),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp

end BeforeCut

end FixedU
