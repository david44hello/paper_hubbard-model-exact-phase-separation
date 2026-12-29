-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RefAverage
public import ExactHubbard.DrawBound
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

open FixedU.Spin Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {R U C₀ p μ a₀ ε δ b₁ : ℝ} {Z : Interaction d}
    {f f' F : Ensemble d L} {I B : Region d L}
open GluePrice GlueAverage

def wallRate (d : Dim) (C₀ : ℝ) :=
  exchangeDensity d.toNat / (2 * d.toReal) + shortFactor d C₀ * ((2*d.toNat+1:ℕ):ℝ)

lemma wall_nn (d : Dim) (h : 0 ≤ C₀) : 0 ≤ wallRate d C₀ := by
  have := Sec1.exchangeDensity_pos d
  have := Sec1.dim_toReal_pos d
  unfold wallRate shortFactor
  positivity

def spatialFee (R C₀ M : ℝ) (I B : Region d L) :=
  wallRate d C₀ * boundaryVol d R I +
    (wallRate d C₀ + refCoeff d C₀) * boundaryVol d R B +
    M * vol d R (layer I B)

lemma reference_draw (h : AllowedAt Z L U C₀ b₁ ε μ) (hl : Lowest Z U a₀ μ L p)
    (hr : R = polaronR d U) (hd : Disjoint I B)
    (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hf : f'.energy Z U a₀ μ Finset.univ 0 ≤ (-p+δ)*volume d U L)
    (k : V d L → ℝ) (E : V d L → ℝ) (M : ℝ)
    (hcap : seaBulkDefect d L R (reducedSlope d U μ C₀) + 2*ε + p ≤ M)
    (he : ∀ t, margin (d := d) U p C₀ ε k I B ≤
      f.energy Z U a₀ μ I k + chargeEdge U f I +
      ((moved f' t).energy Z U a₀ μ B 0 + chargeEdge U (moved f' t) B) +
      (E t + bulkError R (reducedSlope d U μ C₀) I B + bondFee d R I B)) :
    -p * vol d R I + -(δ * volume d U L) ≤
      denseRhs f Z U a₀ μ ε (272*d.toNat) k I +
      (Outside.unifSiteLaw d L).mean E + spatialFee R C₀ M I B := by
  subst R
  let R := polaronR d U
  let m := reducedSlope d U μ C₀
  have hp := polaronR_pos d h.pos
  have ht := (Outside.unifSiteLaw d L).mean_le (fun t _ => he t)
  have h₁ := ref_mean h hl hδ.2 hf B
  simp only [Law.mean_const,Law.mean_add] at ht h₁
  have h₂ := mul_le_mul_of_nonneg_left (GlueAverage.vol_mono hp B) hδ.1
  have h₃ := congrArg (fun t : ℝ => p*t) (GlueAverage.volume_split R hd)
  have h₄ := mul_le_mul_of_nonneg_right hcap
    (show 0 ≤ vol d R (layer I B) by unfold vol R; positivity)
  have hh : bulkError R m I B = seaBulkDefect d L R m * vol d R (layer I B) := by
    rw [bulkError,vol,mul_div_assoc]
  have heq : regionVol (d := d) U (I ∪ B)ᶜ = vol d R (layer I B) := by
    rw [show (I ∪ B)ᶜ = layer I B by ext; simp]; rfl
  rw [GlueAverage.vol_univ] at h₂ h₃
  unfold margin at ht
  rw [hh,heq] at ht
  unfold spatialFee wallRate denseRhs
  unfold boundaryVol at h₁ ⊢
  unfold edgeSize bondFee chargeEdge at *
  unfold m R at *
  unfold volume at ht ⊢
  simp only [div_eq_mul_inv] at ht h₁ h₂ h₃ h₄ ⊢
  linarith only [ht,h₁,h₂,h₃,h₄]

end ExactHubbard.Coherent
