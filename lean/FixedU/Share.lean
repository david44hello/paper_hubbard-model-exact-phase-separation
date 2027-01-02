-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter

namespace Spin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def partValue (A : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ S, if S ⊆ A then f S else 0

def share (f : Finset ι → ℝ) (x : ι) : ℝ :=
  ∑ S : Finset ι, if x ∈ S then f S / S.card else 0

lemma split_share (S : Finset ι) (f : Finset ι → ℝ) (h : f ∅ = 0) :
    (∑ x : ι, if x ∈ S then f S / S.card else 0) = f S := by
  rw [← Finset.sum_filter,show Finset.univ.filter (· ∈ S) = S by ext; simp,
    Finset.sum_const,nsmul_eq_mul]
  rcases S.eq_empty_or_nonempty with h0|h0
  · simp [h0,h]
  · exact mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr h0).ne')

theorem share_all (f : Finset ι → ℝ) (h : f ∅ = 0) : ∑ x, share f x = ∑ S, f S := by
  unfold share
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => split_share S f h

theorem share_map (e : ι ≃ ι) {f g : Finset ι → ℝ} (h : ∀ S, g S = f (e.finsetCongr S))
    (x : ι) : share g x = share f (e x) := by
  unfold share
  refine Eq.trans ?_ (Equiv.sum_comp e.finsetCongr _)
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [h]
  change (if x ∈ S then f (S.map e.toEmbedding) / S.card else 0) =
    (if e x ∈ S.map e.toEmbedding then f (S.map e.toEmbedding) / (S.map e.toEmbedding).card else 0)
  simp

def crossing (A S : Finset ι) : Prop := ¬ Disjoint S A ∧ ¬ S ⊆ A

instance decCrossing (A S : Finset ι) : Decidable (crossing A S) := by
  unfold crossing; infer_instance

def crossingCost (A : Finset ι) (f : Finset ι → ℝ) : ℝ :=
  ∑ S, if crossing A S then |f S| else 0

theorem cross_le_diff (A : Finset ι) (f g k : Finset ι → ℝ)
    (hg : g ∅ = 0)
    (hi : ∀ S ⊆ A, k S = f S)
    (ho : ∀ S, Disjoint S A → k S = g S) :
    ∑ S, k S ≤ partValue A f + (∑ x ∈ Aᶜ, share g x) + crossingCost A k + crossingCost A g := by
  unfold share crossingCost partValue
  rw [Finset.sum_comm (s := Aᶜ),← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hs : S ⊆ A
  · have hz : ∑ x ∈ Aᶜ, (if x ∈ S then g S / S.card else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => ite_eq_right fun h => Finset.mem_compl.mp hx (hs h)
    simp [crossing,hs,hz,hi S hs]
  by_cases hd : Disjoint S A
  · have he : (∑ x ∈ Aᶜ, if x ∈ S then g S / S.card else 0) = g S := by
      refine Eq.trans ?_ (split_share S g hg)
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro x _ hx
      exact ite_eq_right (fun h => hx (Finset.mem_compl.mpr (Finset.disjoint_left.mp hd h)))
    simp [crossing,hs,hd,ho S hd,he]
  have hpart : |∑ x ∈ Aᶜ, if x ∈ S then g S / S.card else 0| ≤ |g S| := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp only [abs_ite,abs_zero,abs_div,Nat.abs_cast]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => by split <;> positivity)).trans_eq ?_
    exact split_share S (fun T => |g T|) (by simp [hg])
  have hcross : crossing A S := ⟨hd,hs⟩
  rw [ite_eq_right hs,ite_eq_left hcross,ite_eq_left hcross]
  linarith only [(abs_le.mp hpart).1, le_abs_self (k S)]

end Spin

end FixedU
