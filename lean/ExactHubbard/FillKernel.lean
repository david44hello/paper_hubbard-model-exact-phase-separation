-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StepKernel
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

open Restore Join
variable {d : Dim} {L : ℕ} [NeZero L] {x : V d L}
    {n j : ℕ} {r : Recorded d L n} {r' : Recorded d L j} {f : Ensemble d L}
    (θ : ℝ) (col : V d L → Bool) (ζ η : TJConf (V d L))

abbrev Entries (W : Type) := TJConf W → TJConf W → ℂ

def evolve {W : Type} [Fintype W] [DecidableEq W] (x : W) (θ : ℝ) (M : Entries W)
    (ζ η : TJConf W) :=
  (retainFactor x θ ζ:ℂ) * retainFactor x θ η * M ζ η +
    (if ζ x = some 0 ∧ η x = some 0 then
      (Real.sin θ:ℂ)^2 * (remSign (stdSign _) {x} ζ:ℂ) *
        remSign (stdSign _) {x} η * M (unfillHoles {x} ζ) (unfillHoles {x} η)
      else 0)

lemma double_phase (col : V d L → Bool) (x : V d L) (n : ℕ) :
    (colourSign col x * (-1:ℝ)^n) * (colourSign col x * (-1:ℝ)^n) = 1 := by
  rw [mul_mul_mul_comm,colourSign_mul_self,← mul_pow]
  norm_num

lemma filled_pair (ψ : Vec d L) (x : V d L) (he : (holes ζ).card = (holes η).card) :
    pairEntry (d := d) (standardGauge col) ζ η (fillUp x ψ) =
      if ζ x = some 0 ∧ η x = some 0 then
        (remSign (stdSign _) {x} ζ:ℂ) * remSign (stdSign _) {x} η *
        pairEntry (d := d) (standardGauge col) (unfillHoles {x} ζ) (unfillHoles {x} η) ψ
      else 0 := by
  rw [pairEntry,fill_entry,fill_entry]
  by_cases hζ : ζ x = some 0
  · by_cases hη : η x = some 0
    · rw [ite_eq_left hζ,ite_eq_left hη,ite_eq_left ⟨hζ,hη⟩,he]
      have hh := congrArg Complex.ofReal (double_phase (d := d) col x (holes η).card)
      rw [Complex.ofReal_mul,Complex.ofReal_one] at hh
      simp only [pairEntry,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
      rw [mul_mul_mul_comm,hh,one_mul]
      ring
    simp [hη]
  simp [hζ]

lemma pair_scale (g : TJConf (V d L) → ℝ) (c : ℝ) (ψ : Vec d L) :
    pairEntry g ζ η ((c:ℂ) • ψ) = (c:ℂ)^2 * pairEntry g ζ η ψ := by
  simp only [pairEntry,LocalGauge.gauged,PiLp.smul_apply,smul_eq_mul,RCLike.inner_apply,
    map_mul,Complex.conj_ofReal]
  ring

lemma branch_kernel (r : Recorded d L n) (i : Fin n) (x : V d L)
    (he : (holes ζ).card = (holes η).card) :
    (∑ j, pairEntry (standardGauge col) ζ η (branch (d := d) x θ (r.ψ i) j)) =
      evolve x θ (fun a b => pairEntry (standardGauge col) a b (r.ψ i)) ζ η := by
  let ψ := r.ψ i
  have h₀ : pairEntry (standardGauge col) ζ η (retain (d := d) x θ ψ) =
      (retainFactor x θ ζ:ℂ) * retainFactor x θ η *
        pairEntry (standardGauge col) ζ η ψ := by
    simp only [pairEntry,retained_entry,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  change pairEntry _ ζ η (retain (d := d) x θ ψ) +
    (pairEntry _ ζ η ((Real.sin θ:ℂ) • fillUp x ψ) +
     pairEntry _ ζ η ((Real.sin θ:ℂ) • removeDown x (r.ψ i))) = _
  rw [no_down,smul_zero,show pairEntry (d := d) (standardGauge col) ζ η 0 = 0 by
      simp [pairEntry,LocalGauge.gauged],add_zero,h₀,pair_scale,filled_pair _ _ _ _ _ he,evolve]
  dsimp only [ψ]
  split <;> ring

def rawKernel (g : TJConf (V d L) → ℝ) (r : Recorded d L n) (ζ η : TJConf (V d L)) :=
  ⟪projectedFamily r g ζ,projectedFamily r g η⟫_ℂ

theorem step_kernel (hr : f.RecordedBy r) (hr' : (step x θ f).RecordedBy r')
    (he : (holes ζ).card = (holes η).card) :
    rawKernel (standardGauge col) r' ζ η =
    evolve x θ (rawKernel (standardGauge col) r) ζ η := by
  have hh := step_entry θ ζ η (standardGauge col) hr hr'
  simp_rw [fun i => branch_kernel θ col ζ η r i x he] at hh
  unfold rawKernel
  rw [PiLp.inner_apply]
  refine hh.trans ?_
  unfold evolve
  split <;> simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const_zero,
    PiLp.inner_apply] <;> rfl

end ExactHubbard.Coherent
