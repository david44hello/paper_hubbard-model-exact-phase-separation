-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubicBudget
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

theorem empty_energy (hA : Z.BoundsAt U C₀ ε L) (f : Ensemble d L) (a₀ m : ℝ)
    (κ : V d L → ℝ) : f.energy Z U a₀ m ∅ κ = 0 := by
  have hz : Z.term L ∅ = 0 := by
    rw [Interaction.term,Pi.add_apply,hA.1.1.zero,hA.2.1.1.zero,add_zero]
  simp [regional,internal,hz,avg_zero]

theorem torus_energy (hA : Z.BoundsAt U C₀ ε L) (f : Ensemble d L) (a₀ m : ℝ)
    (κ : V d L → ℝ) : regionEnergy f Z U a₀ m κ Finset.univ =
      f.energy Z U a₀ m Finset.univ κ := by
  simpa only [empty_energy hA,zero_add,Finset.union_empty,Finset.compl_empty] using
    ((gap_empty (d := d) ∅).three_regions hA f a₀ m κ).symm

theorem torus_read (hL : 4 ≤ L) (hU : 0 < U) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) (m : ℝ) :
    surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (numbered r).ψ) =
      projectedEnergy r U (exchangeDensity d.toNat) m Finset.univ := by
  change surfaceEnergy d _ _ _ (projectedFamily (numbered r) g) = _
  rw [records_surface hg hL hU (numbered_records hr g) hr,projectedEnergy,
    atom_layer _ _ _ _ (fun x _ => projected_D r x)]
  simp only [boundary,Finset.compl_univ,Finset.product_empty,Finset.filter_empty,
    Finset.card_empty,Nat.cast_zero,mul_zero,zero_div,sub_zero,
    Restore.incident,Finset.mem_univ,true_or,ite_true,localVacancies,avg_sum,vacancy_eq hr]
  ring

theorem torus_comparison (h : AllowedAt Z L U C₀ B ε m) (ht : IsEvenTorusSize L)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε) (hr : f.RecordedBy r)
    (hg : IsLocalGauge (torusGraph d.toNat L) g) :
    surfaceEnergy d (polaronR d U) m Finset.univ (amplitudes g (numbered r).ψ) ≤
      f.energy Z U a₀ m Finset.univ 0 + 2*ε * volume d U L +
        272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (D d L) +
        shortFactor d C₀ / polaronR d U^d.toNat *
          (f.avg (localVacancies Finset.univ) + f.avg (D d L)) := by
  have hreg : regionVol (d := d) U (Finset.univ : Region d L) = volume d U L :=
    GlueAverage.vol_univ d L _
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d h.pos) _)
  have he := projected_comparison (A := Finset.univ) h.large h.positive.le h.slope.1
    h.size h.interaction hr (Finset.subset_univ _) (exchangeDensity d.toNat) a₀ 0
    (fun _ => by simp only [Pi.zero_apply]; linarith only [h.large])
  rw [hreg,torus_energy h.interaction] at he
  rw [torus_read ht.1 h.pos hr hg]
  simp only [localVacancies,localDoublons,D,avg_sum,count_eq,Finset.sum_add_distrib] at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_right (abs_le.mp ha).1 hv.le]

end ExactHubbard.Coherent
