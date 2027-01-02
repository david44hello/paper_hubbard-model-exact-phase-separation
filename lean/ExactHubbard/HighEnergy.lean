-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HighOccupancy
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
open RefCells
variable {δ : ℝ}

theorem reference_energy (hA : AllowedAt Z L U C₀ B ε m)
    (ht : IsEvenTorusSize L) (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (hr : f.RecordedBy r) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hl : Lowest Z U a₀ m L p) (hξ : ξ ≤ 1)
    (hf : f.energy Z U a₀ m Finset.univ 0 ≤ (-p+ξ)*volume d U L)
    (ho : f.avg (localVacancies Finset.univ) ≤ rhoStarConst d * volume d U L)
    (hδ : 0 < δ) (hm : |raisedSlope d U m C₀ - kappaConst d| ≤ δ/4)
    (hcost : -p+ξ+2*ε+refLoss d U C₀ ≤ δ/2) :
    surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ (amplitudes g (numbered r).ψ) ≤
      δ * volume d U L := by
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hA.pos) _)
  have hvac : 0 ≤ f.avg (localVacancies Finset.univ) := by
    rw [localVacancies,Join.avg_sum]
    exact Finset.sum_nonneg fun _ _ => avg_empty _ _
  have hb := (mul_le_mul_of_nonneg_right (abs_le.mp hm).2 hvac).trans
    (mul_le_mul_of_nonneg_left (ho.trans (mul_le_of_le_one_left hv.le (Sec1.rhoStar_lt_one d).le))
      (by positivity : 0 ≤ δ/4))
  have hc := ref_cost hA ht ha hr hg hl hξ hf
  rw [torus_reprice ht.1 hA.pos hr hg (raisedSlope d U m C₀)]
  linarith only [hb,hc,mul_le_mul_of_nonneg_right hcost hv.le,mul_pos hδ hv]

theorem surface_fraction {L n q m l : ℕ} [NeZero L] {w η τ : ℝ}
    (ht : IsEvenTorusSize L) (hU : 0 < U)
    {r : Recorded .d3 L n} {f : Ensemble .d3 L} (hr : f.RecordedBy r)
    {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L (polaronR .d3 U) w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hτ : 0 < τ) (hv : WeakExchange.Geometry.ValidCellParams L m l)
    (hξ : 0 ≤ ξ)
    (ho : f.avg (localVacancies Finset.univ) ≤ rhoStarConst .d3 * volume .d3 U L)
    (he : surfaceEnergy .d3 (polaronR .d3 U) (kappaConst .d3) Finset.univ
      (amplitudes g (numbered r).ψ) ≤ δ * volume .d3 U L)
    (h : ∀ [Flex.Mesh], ∀ {ι : Type} [Fintype ι] (y : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι),
      nsq y = 1 → occupation .d3 Finset.univ y ≤ rhoStarConst .d3 * volume .d3 U L →
      surfaceEnergy .d3 (polaronR .d3 U) (kappaConst .d3) Finset.univ y ≤ δ*volume .d3 U L →
      mixBad l K τ η (coord y) Finset.univ ≤ ξ*volume .d3 U L)
    (O : Region .d3 L) :
    surfaceMean q O (badFraction hv hτ q K η (ensemble g hu (numbered r))) ≤ ξ := by
  apply surfaceMean_le hξ
  intro a ha
  refine average_defect ht r hg hu D K hL hk hK (polaronR_pos .d3 hU) hτ hv ?_
    (Finset.mem_filter.mp ha).1
  intro inst t
  rw [GlueAverage.vol_univ]
  refine h _ (amplitudes_unit (g := g) (d := .d3) (L := L) hg.sq_one ((numbered r).shift hu t))
    ((shifted_occupation ht hU hr hg hu t).trans_le ho) ?_
  exact (pull_energy (d := .d3) (g := g) ht.1 hU hg (hu t) (numbered r) _).trans_le he

end ExactHubbard.Coherent
