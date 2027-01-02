-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Incident
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {κ δ : ℝ}

lemma commutator_norm (A B : Op d L) :
    onorm (d := d) (A*B-B*A) ≤ 2 * onorm (d := d) A * onorm (d := d) B := by
  have h : onorm (d := d) (A*B-B*A) ≤ onorm (d := d) (A*B) + onorm (d := d) (B*A) := by
    unfold onorm
    rw [map_sub]
    exact norm_sub_le _ _
  linarith only [h,onorm_mul_le A B,onorm_mul_le B A]

def atPair (A B : Family d L) (T F : SetOfSites d L) :=
  if (T ∩ F).Nonempty then A T * B F - B F * A T else 0

lemma bracket_pairs (A B : Family d L) (S : SetOfSites d L) :
    bracket A B S = ∑ T, ∑ F, if T ∪ F = S then atPair A B T F else 0 := by
  simp only [bracket,atPair,ite_and]

lemma cost_pair (hk : 0 ≤ κ) (x : V d L) (A B : Family d L) (T F : SetOfSites d L) :
    (if x ∈ T ∪ F then Real.exp (κ * (T ∪ F).card) * onorm (d := d) (atPair A B T F) else 0) ≤
    2 * (incident x κ A B T F + incident x κ B A F T) := by
  have hn (A B : Family d L) (T F : SetOfSites d L) : 0 ≤ incident x κ A B T F := by
    unfold incident
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (size_nonneg _ _ _) (size_nonneg _ _ _) | exact mul_nonneg (size_nonneg _ _ _) le_rfl
  have hnn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (hn A B T F) (hn B A F T))
  split
  · rename_i hx
    unfold atPair
    split
    · rename_i h
      have htf : ¬Disjoint T F := Finset.not_disjoint_iff_nonempty_inter.mpr h
      have hft : ¬Disjoint F T := fun ht => htf ht.symm
      have hu : ((T ∪ F).card:ℝ) ≤ (T.card:ℝ) + F.card := by
        exact_mod_cast Finset.card_union_le T F
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hk)
      rw [mul_add,Real.exp_add] at he
      have hmul := mul_le_mul he (commutator_norm (d := d) (A T) (B F))
        (norm_nonneg _) (by positivity)
      refine hmul.trans ?_
      rcases Finset.mem_union.mp hx with hT|hF
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn B A F T))
          (by norm_num : (0:ℝ) ≤ 2))
        simp only [incident,ite_eq_left hT,ite_eq_right hft,sizeCost]
        exact le_of_eq (by ring)
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hn A B T F))
          (by norm_num : (0:ℝ) ≤ 2))
        simp only [incident,ite_eq_left hF,ite_eq_right htf,sizeCost]
        exact le_of_eq (by ring)
    · simpa [onorm] using hnn
  · exact hnn

lemma incident_site (hk : 0 ≤ κ) (x : V d L) (A B : Family d L) :
    (∑ S : SetOfSites d L, if x ∈ S then sizeCost κ (bracket A B) S else 0) ≤
      2 * ((∑ T, ∑ F, incident x κ A B T F) + (∑ F, ∑ T, incident x κ B A F T)) := by
  let k (S : SetOfSites d L) := if x ∈ S then Real.exp (κ*S.card) else 0
  let cost (T F : SetOfSites d L) := k (T ∪ F) * onorm (d := d) (atPair A B T F)
  have h0 (S : SetOfSites d L) :
      (if x ∈ S then sizeCost κ (bracket A B) S else 0) ≤
      ∑ T, ∑ F, if T ∪ F = S then cost T F else 0 := by
    have hK : 0 ≤ k S := by unfold k;split <;> positivity
    rw [show (if x ∈ S then sizeCost κ (bracket A B) S else 0) =
      k S * onorm (d := d) (bracket A B S) by simp [k,sizeCost,ite_mul]]
    have h : onorm (d := d) (bracket A B S) ≤
        ∑ T, ∑ F, onorm (d := d) (if T ∪ F = S then atPair A B T F else 0) := by
      simp only [bracket_pairs,onorm,map_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    apply (mul_le_mul_of_nonneg_left h hK).trans
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ => ?_
    split
    · rename_i ht
      rw [← ht]
    · simp [onorm]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun S _ => h0 S)).trans
  rw [Finset.sum_comm,Finset.sum_comm (f := fun F T => incident x κ B A F T),
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun T _ => ?_
  rw [Finset.sum_comm,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun F _ => ?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,cost,k,ite_mul,zero_mul]
  exact cost_pair hk x A B T F

/-- The weighted interaction commutator bound on a periodic fermion
system uses only intersection of supports. -/
theorem weighted_bracket (A B : Family d L) {κ δ : ℝ} (hk : 0 ≤ κ) (hδ : 0 < δ) :
    weight κ (bracket A B) ≤ 4 / δ * weight (κ+δ) A * weight (κ+δ) B := by
  refine Finset.sup'_le _ _ fun x _ => (incident_site hk x A B).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (incident_bound (κ := κ) A B x hδ)
    (incident_bound (κ := κ) B A x hδ)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_of_eq (by ring)

end BeforeCut

end FixedU
