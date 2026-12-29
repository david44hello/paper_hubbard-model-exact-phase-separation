-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeasuredChannel
public import ExactHubbard.OrderRemoval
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

variable {d : Dim} {L : ℕ} [NeZero L] (A : SetOfSites d L)

/-- Removing the recorded down electrons in the second interior
changes a whole joint vector only by a single phase per charge and
doublon record, independent of the amplitudes within that record. -/
theorem block_removal (q : ℤ) (l : List (V d L × Fin 2))
    (hl : ∀ a ∈ l, a ∉ Swap.sites (d := d) A)
    (F : Occupation d L → Occupation d L → ℂ) :
    eraseModes l (sew (Swap.sites (d := d) A) (fun X Y =>
      phase ((q + signed (d := d) A X) * l.length) * F X Y)) =
    phase ((q + A.card) * l.length) • sew (Swap.sites (d := d) A)
      (fun X Y => eraseModes l (WithLp.toLp 2 (F X)) Y) := by
  rw [sew_right_many l hl]
  ext X
  simp only [sew,vacuum_cross,PiLp.smul_apply,smul_eq_mul]
  let Z := X ∩ Swap.sites (d := d) A
  let c := phase ((q + signed (d := d) A Z) * l.length)
  have he : (WithLp.toLp 2 (fun Y => c * F Z Y) : Vec d L) =
      c • (WithLp.toLp 2 (F Z) : Vec d L) := rfl
  have hphase : c * (-1:ℂ)^(Z.card*l.length) = phase ((q+A.card)*l.length) := by
    have hh := interior_sign A Z q l.length
    have hZ : Z ∩ Swap.sites (d := d) A = Z := Finset.inter_eq_left.mpr Finset.inter_subset_right
    rw [hZ,show phase ((Z.card:ℤ)*l.length) = (-1:ℂ)^(Z.card*l.length) by
      rw [phase,← Nat.cast_mul,zpow_natCast]] at hh
    exact hh
  rw [he,map_smul,PiLp.smul_apply,smul_eq_mul,← hphase]
  unfold Z c
  ring

lemma phase_expect (q : ℤ) (T : Op d L) (ψ : Vec d L) :
    expect T (phase q • ψ) = expect T ψ := by
  rw [expect,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,phase_unit,one_mul]
  rfl

end ExactHubbard.Coherent
