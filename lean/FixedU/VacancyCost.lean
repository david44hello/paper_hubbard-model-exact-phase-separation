-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Potential
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L]

def vacancyMean (ψ : Vec d L) (x : V d L) : ℝ :=
  ∑ X : Finset (V d L × Fin 2), if (x,0) ∉ X ∧ (x,1) ∉ X then ‖ψ X‖^2 else 0

lemma vacancy_nonneg (ψ : Vec d L) (x : V d L) : 0 ≤ vacancyMean (d := d) ψ x :=
  Finset.sum_nonneg fun _ _ => by split <;> positivity

lemma unit_cost (A : Op d L) (ψ : Vec d L) :
    |(⟪ψ,A ψ⟫_ℂ).re| ≤ onorm (d := d) A * ‖ψ‖^2 := by
  have h := (Complex.abs_re_le_norm (⟪ψ,A ψ⟫_ℂ)).trans (norm_inner_le_norm _ _)
  apply h.trans
  have ha : ‖A ψ‖ ≤ onorm (d := d) A * ‖ψ‖ := (LinearMap.toContinuousLinearMap A).le_opNorm ψ
  linarith only [mul_le_mul_of_nonneg_left ha (norm_nonneg ψ)]

theorem cost_vacancy (S : SetOfSites d L) (A : Op d L) (hA : A.IsSymmetric)
    (ha : ∀ χ : Vec d L, χ ∈ projectedSpace (V d L) →
      Perturbation.noVacancy (d := d) S χ → A χ = 0)
    (ψ : Vec d L) (hp : ψ ∈ projectedSpace (V d L)) :
    |(⟪ψ, A ψ⟫_ℂ).re| ≤ onorm (d := d) A * ∑ x ∈ S, vacancyMean (d := d) ψ x := by
  classical
  let full (X : Finset (V d L × Fin 2)) := ∀ x ∈ S, ∃ i, (x,i) ∈ X
  let χ : Vec d L := WithLp.toLp 2 (fun X => if full X then ψ X else 0)
  have hχ : A χ = 0 := by
    apply ha
    · intro X hX
      simp [χ,hp X hX]
    · intro X hX
      by_contra hf
      exact hX (by simp [χ,show ¬full X from hf])
  have he : ⟪ψ-χ,A (ψ-χ)⟫_ℂ = ⟪ψ,A ψ⟫_ℂ := by
    rw [map_sub,hχ,sub_zero,inner_sub_left,← hA χ ψ,hχ,inner_zero_left,sub_zero]
  rw [← he]
  refine (unit_cost (d := d) A (ψ-χ)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2]
  unfold vacancyMean
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_le_sum fun X _ => ?_
  have hh (x : V d L) (_ : x ∈ S) :
      0 ≤ if (x,0) ∉ X ∧ (x,1) ∉ X then ‖ψ X‖^2 else 0 := by split <;> positivity
  by_cases hx : full X
  · simpa [χ,hx] using Finset.sum_nonneg hh
  · unfold full at hx
    push Not at hx
    obtain ⟨x,hxs,hx⟩ := hx
    have he : ¬ full X := fun hf => by obtain ⟨i,hi⟩ := hf x hxs; exact hx i hi
    simpa [χ,he,hx] using Finset.single_le_sum hh hxs

end FixedU
