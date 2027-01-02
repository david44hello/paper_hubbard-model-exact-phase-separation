-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.VacancyLift
public import FixedU.UniformZ
public import FixedU.SpatialCore
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L q h : ℕ} [NeZero L] {U C m A b u r η : ℝ}
variable {Z : Perturbation d} {B : Rotation d L}

theorem Physical.ground_window (hw : Physical B Z U C) (ha : 0 ≤ A)
    (hp : 0 < U) (hc : 4 * C ≤ U) (hU : C + 2*d.toReal - m ≤ U)
    (hv : ProjectedWindow Z L q (exchangeJ U) m A b u r)
    (hh : h ≤ torusSites d L)
    (he : |Z.excess (exchangeJ U) L h - m * holeDensity d L h| ≤ η)
    {ψ : Vec d L} (hg : IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ) :
    windowWeight (d := d) q u r (B.Y ψ) ≤ A * ((η + 2 * remainder U) * torusSites d L) + b := by
  have ht := hw.window_bound ha hU hv hh _ ((hw.preserves h hh ψ).mpr hg.1)
  have hk := (abs_le.mp (B.error_bound U hw.residual hg.2.1)).1
  rw [hg.2.2, ← raw_actual U hh] at hk
  have hf := (abs_le.mp (hw.energies hp hc h hh).2.2).2
  have hn : 0 < (torusSites d L : ℝ) := by
    have := NeZero.pos L
    unfold torusSites
    positivity
  have hζ := (abs_le.mp he).2
  rw [Perturbation.excess,dite_eq_right (NeZero.ne L),holeDensity,← mul_div_assoc,← sub_div,
    div_le_iff₀ hn,HubbardCoexistence.excessY] at hζ
  rw [B.Y.norm_map,hg.2.1,one_pow,mul_one,mul_one] at ht
  apply ht.trans
  gcongr A * ?_ + _
  linarith only [hk,hf,hζ]

end FixedU
