-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.TwoBonds
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L}

/-- Only subsets of S enter its bracket coefficient. -/
lemma bracket_local (S : SetOfSites d L) :
    bracket plus minus S = ∑ T ∈ S.powerset, ∑ F ∈ S.powerset,
      if T ∪ F = S ∧ (T ∩ F).Nonempty then plus T * minus F - minus F * plus T else 0 := by
  unfold bracket
  have hf (T : SetOfSites d L) :
      (∑ F ∈ S.powerset, if T ∪ F = S ∧ (T ∩ F).Nonempty then
        plus T * minus F - minus F * plus T else 0) =
      ∑ F : SetOfSites d L, if T ∪ F = S ∧ (T ∩ F).Nonempty then
        plus T * minus F - minus F * plus T else 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun F _ hF => ite_eq_right fun h => hF ?_
    exact Finset.mem_powerset.mpr (h.1 ▸ Finset.subset_union_right)
  simp_rw [hf]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => ?_
  refine Finset.sum_eq_zero fun F _ => ite_eq_right fun h => hT ?_
  exact Finset.mem_powerset.mpr (h.1 ▸ Finset.subset_union_left)

lemma comm_bound (T F : SetOfSites d L) :
    onorm (d := d) (plus T * minus F - minus F * plus T) ≤ 512 := by
  have hsub (X Y : Op d L) : onorm (d := d) (X-Y) ≤ onorm (d := d) X + onorm (d := d) Y := by
    unfold onorm
    rw [map_sub]
    exact norm_sub_le _ _
  exact (hsub _ _).trans ((add_le_add (prod_bound (plus_bound T) (minus_bound F))
    (prod_bound (minus_bound F) (plus_bound T))).trans_eq (by norm_num))

lemma bracket_bound (hs : S.card = 3) :
    onorm (d := d) (bracket plus minus S) ≤ 32768 := by
  rw [bracket_local]
  refine (sum_bound _ _ (C := (S.powerset.card:ℝ)*512) fun T _ =>
    sum_bound _ _ fun F _ => ?_).trans ?_
  · split
    · exact comm_bound _ _
    · simp [onorm]
  · norm_num [hs,Finset.card_powerset]

/-- The mixed-bond term in Lemma 2.1. The numerical constant is a
uniform overestimate, independent of dimension, support and volume. -/
theorem cross_bond (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (hu : 0 < U) :
    CrossBond d L U 8192 := by
  intro S hS
  refine ⟨?_,fun _ hp hs => three_zero U hS hp hs⟩
  apply (norm_compress _).trans
  rw [second,Pi.add_apply,Pi.smul_apply,(zero_large (by omega : 2 < S.card)).1,zero_add]
  unfold onorm
  rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (bracket_bound hS) (inv_nonneg.mpr hu.le)).trans_eq ?_
  unfold exchangeJ
  ring

end BeforeCut

end FixedU
