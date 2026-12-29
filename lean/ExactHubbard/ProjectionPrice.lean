-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NearBuffer
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore

def projectionFee (d : Dim) (M : ℕ) (z C₀ ε U : ℝ) :=
  2 * ε * (collarFactor d M * z^d.toNat) +
    shortFactor d C₀ / polaronR d U^d.toNat * countFactor d M z

def AllowsProjection (d : Dim) (C₀ U : ℝ) : Prop :=
  128 * (272 * (d.toNat:ℝ) + 2 * shortFactor d C₀) ≤ U

lemma projection_doublons {C₀ U D : ℝ} (hr : 1 ≤ polaronR d U) (hc : 0 < C₀)
    (h : AllowsProjection d C₀ U) (hd : 0 ≤ D) :
    272 * (d.toNat:ℝ) * polaronR d U^2 * D +
      shortFactor d C₀ / polaronR d U^d.toNat * (2*D) ≤ polaronR d U^2 * U * D / 128 := by
  have ht : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
  have hs := (div_le_self ht (one_le_pow₀ (n := d.toNat) hr)).trans
    (le_mul_of_one_le_right ht (one_le_pow₀ (n := 2) hr))
  unfold AllowsProjection at h
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg (polaronR d U)) hd),
    mul_le_mul_of_nonneg_right hs hd]

lemma fee_mono {M : ℕ} {U C₀ ε z w : ℝ} (hu : 0 < U) (hc : 0 < C₀)
    (he : 0 ≤ ε) (hz : 0 < z) (hw : z ≤ w) :
    projectionFee d M z C₀ ε U ≤ projectionFee d M w C₀ ε U := by
  have hρ := Sec1.rhoStarConst_pos d
  have hr := polaronR_pos d hu
  unfold projectionFee countFactor collarFactor shortFactor
  gcongr

lemma fee_small (d : Dim) (M : ℕ) (z C₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ᶠ U : ℝ in atTop, AllowsProjection d C₀ U ∧
      ∀ ε ∈ Set.Icc (0:ℝ) ε₁, projectionFee d M z C₀ ε U ≤ η := by
  have h₁ : Tendsto (fun e : ℝ => 2 * e * (collarFactor d M * z^d.toNat)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 2).mul_const
      (collarFactor d M * z^d.toNat)
  have h₂ : Tendsto (fun U : ℝ => shortFactor d C₀ / polaronR d U^d.toNat *
      countFactor d M z) atTop (𝓝 0) := by
    have hr := (tendsto_pow_atTop (n := d.toNat) (by cases d <;> decide)).comp (radii d)
    have ht : Tendsto (fun U : ℝ => shortFactor d C₀ / polaronR d U^d.toNat)
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hr
    simpa using ht.mul_const (countFactor d M z)
  obtain ⟨e,he,h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h₁.eventually (ge_mem_nhds (half_pos hη)))
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_ge_atTop (128 * (272 * (d.toNat:ℝ) + 2 * shortFactor d C₀)),
    h₂.eventually (ge_mem_nhds (half_pos hη))] with U hu hs
  refine ⟨hu,fun ε he' => ?_⟩
  have hh : 2 * ε * (collarFactor d M * z^d.toNat) ≤ η / 2 := by
    rcases he'.1.eq_or_lt with hzero|hp
    · rw [← hzero]; simpa using (half_pos hη).le
    exact h ⟨hp,he'.2⟩
  exact (add_le_add hh hs).trans_eq (add_halves _)

end ExactHubbard.Layout
