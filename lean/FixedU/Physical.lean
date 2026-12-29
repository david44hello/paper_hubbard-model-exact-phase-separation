-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PairRemoval
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {C U : ℝ} {Z : Perturbation d}

/-- The remaining construction concerns only the local interaction and
the conjugation. Pair removal and global charge commutation are consequences. -/
structure Physical (B : Rotation d L) (Z : Perturbation d) (U C : ℝ) : Prop where
  preserves : B.Preserves
  residual : B.Residual U
  projected : B.Projected U Z
  interaction : ∃ W, LocalDecomposition B.W W C

namespace Physical
variable {B : Rotation d L} (h : Physical B Z U C)
include h

theorem commute : Commute (D d L) B.W := by
  obtain ⟨_,hw⟩ := h.interaction
  exact hw.commute_D

theorem removal : B.Removal C := by
  obtain ⟨_,hw⟩ := h.interaction
  exact B.removal_of_local hw

/-- Lemma 2.2 for every sector simultaneously. -/
theorem energies (hp : 0 < U) (hU : 4*C ≤ U) :
    ∀ k ≤ torusSites d L,
      groundEnergy (B.K U) (sectorH d L k) = Z.F (exchangeJ U) L k ∧
      (∀ ψ ∈ sectorH d L k, ‖ψ‖ = 1 →
        Z.F (exchangeJ U) L k + U/2 * expect (D d L) ψ ≤ expect (B.K U) ψ) ∧
      |rawH d L U k - Z.F (exchangeJ U) L k| ≤ torusSites d L * remainder U :=
  fun _ hk => sector_conclusions hp hU h.preserves h.residual h.projected h.commute h.removal hk

end Physical

def PhysicalLaw (d : Dim) : Prop :=
  ∃ C₀ C : ℝ, 0 ≤ C₀ ∧ 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∃ Z : Perturbation d, Z.Admissible (exchangeJ U) C₀ (C * (Real.log U ^ 4 / U)) ∧
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∃ B : Rotation d L, Physical B Z U C

theorem effective_of_physical (h : PhysicalLaw d) : EffectiveLaw d := by
  obtain ⟨C₀,C,h₀,hC,h⟩ := h
  refine ⟨C₀,C,h₀,hC,?_⟩
  filter_upwards [h] with U hu
  obtain ⟨Z,hZ,hb⟩ := hu
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hb] with L hL
  intro inst ht
  obtain ⟨B,hp⟩ := hL ht
  exact ⟨B,hp.preserves,hp.residual,hp.projected,hp.commute,hp.removal⟩

end FixedU
