-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.NormCut
public import FixedU.ZPackBounds
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {κ δ : ℝ}

def sizeCost (κ : ℝ) (A : Family d L) (S : SetOfSites d L) :=
  Real.exp (κ*S.card) * onorm (d := d) (A S)

lemma size_nonneg (κ : ℝ) (A : Family d L) (S : SetOfSites d L) :
    0 ≤ sizeCost κ A S := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

lemma size_mono {κ' : ℝ} (h : κ ≤ κ') (A : Family d L) (S : SetOfSites d L) :
    sizeCost κ A S ≤ sizeCost κ' A S :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))) (norm_nonneg _)

lemma weight_nn (κ : ℝ) (A : Family d L) : 0 ≤ weight κ A := by
  apply le_trans _ (weight_at (A := A) (κ := κ) le_rfl 0)
  refine Finset.sum_nonneg fun S _ => ?_
  split <;> [exact size_nonneg _ _ _;exact le_rfl]

lemma weight_mono {κ' : ℝ} (h : κ ≤ κ') (A : Family d L) :
    weight κ A ≤ weight κ' A := by
  refine Finset.sup'_le _ _ fun x _ => le_trans ?_ (weight_at le_rfl x)
  refine Finset.sum_le_sum fun S _ => ?_
  split <;> [exact size_mono h A S;exact le_rfl]

lemma weight_add (κ : ℝ) (A B : Family d L) :
    weight κ (A+B) ≤ weight κ A + weight κ B := by
  refine Finset.sup'_le _ _ fun x _ =>
    le_trans ?_ (add_le_add (weight_at le_rfl x) (weight_at le_rfl x))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (onorm_add_le _ _) (Real.exp_pos _).le
  · simp

lemma weight_scale (κ : ℝ) (A : Family d L) (t : ℂ) :
    weight κ (t • A) ≤ ‖t‖ * weight κ A := by
  refine Finset.sup'_le _ _ fun x _ =>
    le_trans ?_ (mul_le_mul_of_nonneg_left (weight_at le_rfl x) (norm_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · simp only [Pi.smul_apply,onorm,map_smul,norm_smul]
    exact le_of_eq (mul_left_comm _ _ _)
  · simp

lemma size_loss (A : Family d L) (S : SetOfSites d L) (hδ : 0 < δ) :
    sizeCost κ A S * S.card ≤ sizeCost (κ+δ) A S / δ := by
  have h : δ * S.card ≤ Real.exp (δ*S.card) := by linarith [Real.add_one_le_exp (δ*S.card)]
  rw [le_div_iff₀ hδ,sizeCost,sizeCost,add_mul,Real.exp_add]
  have hs := mul_le_mul_of_nonneg_left h (size_nonneg κ A S)
  unfold sizeCost at hs
  linarith only [hs]

def incident (x : V d L) (κ : ℝ) (A B : Family d L) (T F : SetOfSites d L) :=
  if x ∈ T then sizeCost κ A T * (if Disjoint F T then 0 else sizeCost κ B F) else 0

lemma incident_bound (A B : Family d L) (x : V d L) (hδ : 0 < δ) :
    (∑ T, ∑ F, incident x κ A B T F) ≤ weight (κ+δ) A / δ * weight (κ+δ) B := by
  have hb := weight_nn κ B
  have he : (∑ T, ∑ F, incident x κ A B T F) ≤
      (∑ T : SetOfSites d L, if x ∈ T then sizeCost (κ+δ) A T else 0) / δ * weight κ B := by
    rw [Finset.sum_div,Finset.sum_mul]
    refine Finset.sum_le_sum fun T _ => ?_
    by_cases hx : x ∈ T
    · simp only [incident,ite_eq_left hx,← Finset.mul_sum]
      have h := touch_sum T (sizeCost κ B) (weight κ B) (size_nonneg _ _)
        (fun y _ => weight_at le_rfl y)
      refine (mul_le_mul_of_nonneg_left h (size_nonneg _ _ _)).trans ?_
      rw [mul_comm (weight κ B),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (size_loss _ _ hδ) hb
    · simp [incident,hx]
  exact he.trans (mul_le_mul (div_le_div_of_nonneg_right (weight_at le_rfl x) hδ.le)
    (weight_mono (le_add_of_nonneg_right hδ.le) B) hb (div_nonneg (weight_nn _ _) hδ.le))

end BeforeCut

end FixedU
