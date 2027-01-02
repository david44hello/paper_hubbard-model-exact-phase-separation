-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.VacancyMeasure
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L q h : ℕ} [NeZero L] {U C m A b u r : ℝ}
variable {Z : Perturbation d} {B : Rotation d L}

/-- An affine upper bound for an observable of the vacancy set in every
projected sector. The term b includes the volume, so this is homogeneous. -/
def ProjectedWindow (Z : Perturbation d) (L q : ℕ) [NeZero L] (J m A b u r : ℝ) : Prop :=
  ∀ k ≤ torusSites d L, ∀ φ ∈ sectorP d L k,
    windowWeight (d := d) q u r φ ≤ A * grandZ Z J m k φ + b * ‖φ‖^2

namespace Physical

/-- The chemical term increases by at most the decrease in the interaction
penalty after an electron is removed. All translated windows are unchanged. -/
theorem window_charge (hw : Physical B Z U C) (ha : 0 ≤ A)
    (hU : C + 2*d.toReal - m ≤ U)
    (hv : ProjectedWindow Z L q (exchangeJ U) m A b u r)
    (j : ℕ) (hh : h ≤ torusSites d L) {ψ : Vec d L} (hp : ψ ∈ sectorH d L h)
    (hc : Charge (d := d) j ψ) :
    windowWeight (d := d) q u r ψ ≤ A * (expect B.W ψ +
      (U*j + (2*d.toReal-m)*h - Z.F (exchangeJ U) L 0) * ‖ψ‖^2) + b * ‖ψ‖^2 := by
  induction j generalizing h ψ with
  | zero =>
    have hp0 := charge_zero_projected hc
    have hbase := hv h hh ψ ⟨hp0,hp⟩
    rw [grandZ] at hbase
    rw [expect,hw.projected ψ hp0]
    convert hbase using 1
    ring
  | succ j ih =>
    by_cases hz : ψ = 0
    · subst ψ
      simp [window_zero,expect]
    have hs := sector_room hp hc hz
    have hstep := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
      ih hs (removeComponent_sectorH hs hp x) (removeComponent_charge hc x)
    rw [window_remove q u r hc,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      sum_norm_sq_removeComponent hc] at hstep
    obtain ⟨W,hW⟩ := hw.interaction
    have cost := sum_expect_removeComponent_le B.W W (C/2) hW.total_eq hW.outside
      hW.toProjectorDecomposition.doublon_zero hW.moment hc
    apply hstep.trans
    gcongr A * ?_ + _
    push_cast
    linarith only [cost,mul_le_mul_of_nonneg_right hU (sq_nonneg ‖ψ‖)]

/-- Step 1 of the spatial proof in dual form. Iterating the local removal
map transfers every projected window bound, with no loss in its constants. -/
theorem window_bound (hw : Physical B Z U C) (ha : 0 ≤ A)
    (hU : C + 2*d.toReal - m ≤ U)
    (hv : ProjectedWindow Z L q (exchangeJ U) m A b u r)
    (hh : h ≤ torusSites d L) (ψ : Vec d L) (hp : ψ ∈ sectorH d L h) :
    windowWeight (d := d) q u r ψ ≤ A * (expect (B.K U) ψ +
      ((2*d.toReal-m)*h - Z.F (exchangeJ U) L 0) * ‖ψ‖^2) + b * ‖ψ‖^2 := by
  have each (i : Fin (torusSites d L+1)) :
      windowWeight (d := d) q u r (slice (d := d) ψ i) ≤ A *
        (U * expect (D d L) (slice (d := d) ψ i) + expect B.W (slice (d := d) ψ i) +
          ((2*d.toReal-m)*h - Z.F (exchangeJ U) L 0) * ‖slice (d := d) ψ i‖^2) +
          b * ‖slice (d := d) ψ i‖^2 := by
    rw [d_charge (charge_slice ψ i)]
    convert hw.window_charge ha hU hv i hh (sector_slice hp i) (charge_slice ψ i) using 1
    ring
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => each i
  simp only [window_slice,Finset.sum_add_distrib,← Finset.mul_sum,sum_mass_slice,
    sum_expect _ hw.commute,sum_expect _ (Commute.refl _)] at ht
  rw [Rotation.K_expect]
  exact ht

end Physical

end FixedU
