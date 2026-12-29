-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ProjectedPrices
public import WeakExchange.SecondCrudeMean
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface WeakExchange.JointState
open Crude Whitney Reading WeakExchange.Geometry CrudeApply GlueAverage CellSurface
namespace Marginal.Reference
variable {d : Dim} {L m q l h T n : ℕ} [NeZero L] {M R w C Cang ς ζ τ : ℝ}
    {g : TJConf (V d L) → ℝ} {u : V d L → Occupation d L → ℝ}

def load (R : ℝ) (Y : Region d L) (g : TJConf (V d L) → ℝ) (φ : Recorded d L n) :=
  R^2 * kinetic d Y (amplitudes g φ.ψ) + occupation d Y (amplitudes g φ.ψ)

lemma sum_load (R : ℝ) (Y : Region d L) (g : TJConf (V d L) → ℝ) (φ : Recorded d L n) :
    load R Y g φ =
      ∑ i, (R^2 * kinetic d Y (φ.waves g i) + occupation d Y (φ.waves g i)) := by
  rw [load,← kinetic_register,← occupation_register,Finset.mul_sum,Finset.sum_add_distrib]
  rfl

lemma average_load (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t)) (Y : Region d L) (φ : Recorded d L n)
    (hφ : load R Finset.univ g φ ≤ C * vol d R (Finset.univ : Region d L)) :
    (Outside.unifSiteLaw d L).mean (fun t => load R Y g (φ.shift hu t)) ≤ C * vol d R Y := by
  let r := Y.card / (torusSites d L:ℝ)
  have hh : r * load R Finset.univ g φ ≤ C * vol d R Y := by
    refine (mul_le_mul_of_nonneg_left hφ (show 0 ≤ r by unfold r; positivity)).trans_eq ?_
    rw [mul_left_comm,show r * vol d R (Finset.univ : Region d L) = _ from Spin.fraction_vol Y R]
  refine le_trans ?_ hh
  simp_rw [sum_load,Law.mean_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Law.mean_add,Law.mean_scale]
  have h := Spin.mean_kinetic hg hu (φ.projected i) Y
  have e := Spin.mean_occupation hg hu (φ.projected i) Y
  unfold Recorded.waves Recorded.shift r
  dsimp only [ExactHubbard.Coherent.movedRecord]
  rw [e,mul_add,mul_left_comm (Y.card / (torusSites d L:ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_left h (sq_nonneg _)) le_rfl

lemma enlarged_load (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hu : ∀ t, Spin.shiftSigns (d := d) t (u t))
    (hR : 0 < R) (hq : 0 < q) (hd : q ∣ L) (hC : 0 ≤ C)
    (φ : Recorded d L n) (hφ : load R Finset.univ g φ ≤ C * vol d R (Finset.univ : Region d L))
    {z : Sites d L} (hz : z ∈ corners d L q) :
    (Outside.unifSiteLaw d L).mean (fun t =>
      load R (enlarged d L q z) g (φ.shift hu t)) ≤ C * 3^d.toNat * ((q:ℝ)/R)^d.toNat := by
  refine (average_load hg hu _ φ hφ).trans ?_
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (Outside.enlarged_card_le hq hd hz)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcard (pow_nonneg hR.le d.toNat))
    hC).trans_eq ?_
  rw [div_pow]
  push_cast
  ring

end Marginal.Reference

end FixedU
