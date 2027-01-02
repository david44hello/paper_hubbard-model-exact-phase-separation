-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SequentialRecord
public import ExactHubbard.LayerProjection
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

lemma erase_scale (ψ : Vec d L) (r : ℝ) (D : SetOfSites d L) :
    Ensemble.eraseBranch (d := d) ((r:ℂ) • ψ) D =
      (r:ℂ) • Ensemble.eraseBranch (d := d) ψ D := by
  have he (θ : Occupation d L → ℝ) : weighted (d := d) θ ((r:ℂ) • ψ) =
      (r:ℂ) • weighted (d := d) θ ψ := by
    ext X
    simp [weighted]; ring
  rw [Ensemble.eraseBranch,he,map_smul]
  rfl

lemma projection_point (hu : 4 ≤ U) (hl : 3 ≤ L) (h : Disjoint I J)
    (ψ : Vec d L) (hd : ∀ x ∉ I ∪ J, doubleOp x ψ = 0) (a μ : ℝ) :
    let T := layerTest (d := d) U a μ (I ∪ J)ᶜ
    expect T ψ ≤ (∑ D ∈ J.powerset, ∑ E ∈ I.powerset,
        expect T (erase (d := d) I E (erase (d := d) J D ψ))) +
      272 * (d.toNat:ℝ) * polaronR d U ^ 2 * expect (edgeD (d := d) I J) ψ := by
  intro T
  rw [← record_both h hd]
  by_cases hz : ψ = 0
  · subst ψ
    have he (D : SetOfSites d L) : Ensemble.eraseBranch (d := d) 0 D = 0 := by
      simpa using erase_scale (d := d) 0 0 D
    simp [he,expect]
  have hp := norm_pos_iff.mpr hz
  let r := ‖ψ‖⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  have hn : ‖(r:ℂ) • ψ‖ = 1 := by simp [r,norm_smul,hp.ne']
  let f := Pure (d := d) ((r:ℂ) • ψ) hn
  obtain ⟨n,R,hR⟩ := recorded_exists f
  have h₁ : ∀ x ∉ I ∪ J, f.avg (doubleOp x) = 0 := by
    intro x hx
    rw [pure_avg hn,expect,map_smul,hd x hx,smul_zero,inner_zero_right,Complex.zero_re]
  have he : (projectedEnsemble R).avg T =
      ∑ D, expect T (Ensemble.eraseBranch (d := d) ((r:ℂ) • ψ) D) := by
    change (∑ i, expect T (R.ψ i)) = _
    rw [recorded_mean hR]
    change (∑ _ : Fin 1, ∑ D, expect T (Ensemble.eraseBranch (d := d) ((r:ℂ) • ψ) D)) = _
    rw [Fin.sum_univ_one]
  have hh := projected_layer hu hl h h₁ hR a μ
  dsimp only at hh
  rw [he,pure_avg hn,pure_avg hn] at hh
  simp only [erase_scale,avg_smul,← Finset.mul_sum] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  unfold T at *
  linarith only [hh]

theorem projection_sum {ι : Type} [Fintype ι] (hu : 4 ≤ U) (hl : 3 ≤ L) (h : Disjoint I J)
    (F : ι → Vec d L) (hd : ∀ i, ∀ x ∉ I ∪ J, doubleOp x (F i) = 0) (a μ : ℝ) :
    let T := layerTest (d := d) U a μ (I ∪ J)ᶜ
    tested (d := d) T F ≤
      (∑ i, ∑ D ∈ J.powerset, ∑ E ∈ I.powerset,
        expect T (erase (d := d) I E (erase (d := d) J D (F i)))) +
      272 * (d.toNat:ℝ) * polaronR d U ^ 2 * tested (d := d) (edgeD (d := d) I J) F := by
  intro T
  rw [tested,tested,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => projection_point hu hl h (F i) (hd i) a μ

end ExactHubbard.Coherent
