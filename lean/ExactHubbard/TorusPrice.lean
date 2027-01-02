-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TorusRead
public import ExactHubbard.TorusLoad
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

open FixedU.Marginal Join Restore
variable {d : Dim} {L n : ℕ} [NeZero L] {U C₀ a₀ p m ε B ξ : ℝ} {Z : Interaction d}
    {r : Recorded d L n} {f : Ensemble d L} {g : TJConf (V d L) → ℝ}

def raisedSlope (d : Dim) (U m C₀ : ℝ) := m + shortFactor d C₀ / polaronR d U^d.toNat

def refLoss (d : Dim) (U C₀ : ℝ) :=
  (544*(d.toNat:ℝ) + 2*shortFactor d C₀) / polaronR d U^d.toNat

theorem torus_reprice (hL : 4 ≤ L) (hU : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (m m' : ℝ) :
    surfaceEnergy d (polaronR d U) m' Finset.univ (amplitudes g (numbered r).ψ) =
      surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (numbered r).ψ) +
        (m-m') * f.avg (localVacancies Finset.univ) := by
  change surfaceEnergy d _ _ _ (projectedFamily (numbered r) g) =
    surfaceEnergy d _ _ _ (projectedFamily (numbered r) g) + _
  rw [records_surface hg hL hU (numbered_records hr g) hr,
    records_surface hg hL hU (numbered_records hr g) hr]
  ring

theorem ref_cost (h : AllowedAt Z L U C₀ B ε m) (ht : IsEvenTorusSize L)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hl : Lowest Z U a₀ m L p) (hξ : ξ ≤ 1)
    (hf : f.energy Z U a₀ m Finset.univ 0 ≤ (-p+ξ)*volume d U L) :
    surfaceEnergy d (polaronR d U) (raisedSlope d U m C₀) Finset.univ
        (amplitudes g (numbered r).ψ) ≤
      (-p+ξ+2*ε+refLoss d U C₀) * volume d U L := by
  have hu := h.pos
  have hc := h.positive
  have hj : exchangeJ U ≤ 1 := (div_le_one hu).mpr (by linarith only [h.large])
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hu) _)
  have hd := doublon_ref h hl hξ hf
  have hD : f.avg (D d L) ≤ 2 * volume d U L :=
    hd.trans (mul_le_mul_of_nonneg_right (by linarith only [hj]) hv.le)
  have hR := polaronR_pos d hu
  have h₁ := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 272*(d.toNat:ℝ)*polaronR d U^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hD
    (show 0 ≤ shortFactor d C₀ / polaronR d U^d.toNat by unfold shortFactor; positivity)
  have he := torus_comparison h ht ha hr hg
  rw [torus_reprice ht.1 hu hr hg m]
  have hh := congrArg (fun y : ℝ => 544 * (d.toNat:ℝ) * y) (scaled_volume d hu (volume d U L))
  simp only [raisedSlope,refLoss,div_eq_mul_inv] at hh h₂ he ⊢
  linarith only [h₁,h₂,hh,hf,he]

end ExactHubbard.Coherent
