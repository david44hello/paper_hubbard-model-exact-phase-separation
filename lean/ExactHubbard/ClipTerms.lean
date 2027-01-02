-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ClippedTrial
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

open Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {n n' : ℕ} {r : Recorded d L n} {r' : Recorded d L n'}
    {g : TJConf (V d L) → ℝ} {A S : Region d L} {U R C₀ μ ε a₀ : ℝ}
    {Z : Interaction d} {f : Ensemble d L} {κ : Type} [Fintype κ]
    {F : TJConf (V d L) → EuclideanSpace ℂ κ}

def changeCost (Z : Interaction d) (S B : Region d L) :=
  if Disjoint B S then 0 else shortNorm Z L B + tailNorm Z L B

lemma changeCost_nonneg (Z : Interaction d) (S B : Region d L) : 0 ≤ changeCost Z S B := by
  rw [changeCost]
  split
  · exact le_rfl
  exact add_nonneg (onorm_nonneg _) (onorm_nonneg _)

lemma change_one (hA : Z.BoundsAt U C₀ ε L) (θ : V d L → ℝ) (f : Ensemble d L)
    (S B : Region d L) :
    internal (run θ f S.toList) Z U B ≤
      internal f Z U B + 2 * polaronR d U^2 * changeCost Z S B := by
  unfold changeCost internal
  split
  · rename_i hd
    have he : ∀ x ∈ S.toList, x ∉ B := fun x hx hb =>
      Finset.disjoint_left.mp hd hb (Finset.mem_toList.mp hx)
    have ho : OutsideCommute B (Z.term L B) :=
      ((hA.1.1 B).2.1).add ((hA.2.1.1 B).2.1)
    rw [run_outside _ _ _ ho he,mul_zero,add_zero]
  have ha (v : Ensemble d L) : |v.avg (Z.term L B)| ≤ shortNorm Z L B + tailNorm Z L B := by
    rw [Interaction.term,Pi.add_apply,avg_add]
    exact (abs_add_le _ _).trans (add_le_add (avg_norm _ _) (avg_norm _ _))
  have h := mul_le_mul_of_nonneg_left
    (show (run θ f S.toList).avg (Z.term L B) - f.avg (Z.term L B) ≤
        2 * (shortNorm Z L B + tailNorm Z L B) by
      linarith only [(abs_le.mp (ha (run θ f S.toList))).2,(abs_le.mp (ha f)).1])
    (sq_nonneg (polaronR d U))
  linarith only [h]

lemma change_cost_sum (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀)
    (S : Region d L) :
    (∑ B, changeCost Z S B) ≤ (shortFactor d C₀ + ε) * exchangeJ U * S.card := by
  unfold changeCost
  apply touch_sum
  · exact fun B => add_nonneg (onorm_nonneg _) (onorm_nonneg _)
  intro x _
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  rw [add_mul]
  refine le_trans ?_ (add_le_add (Remove.short_moment hA hj hc x) (Remove.long_moment hA x))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun B _ => by split <;> simp [shortNorm,tailNorm]

theorem change_terms (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀)
    (θ : V d L → ℝ) (A S : Region d L) (f : Ensemble d L) :
    (∑ B ∈ A.powerset, internal (run θ f S.toList) Z U B) ≤
      (∑ B ∈ A.powerset, internal f Z U B) +
        2 * (shortFactor d C₀ + ε) * regionVol (d := d) U S := by
  have hh := Finset.sum_le_sum (s := A.powerset) fun B _ => change_one hA θ f S B
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have hc' := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A.powerset)
    (fun B _ _ => changeCost_nonneg Z S B)).trans (change_cost_sum hA hu hc S)
  apply hh.trans
  refine add_le_add_right ((mul_le_mul_of_nonneg_left hc' (by positivity)).trans_eq ?_) _
  rw [regionVol,← scaled_volume d hu]
  ring

end ExactHubbard.Coherent
