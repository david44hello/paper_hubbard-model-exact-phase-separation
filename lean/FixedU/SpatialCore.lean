-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Count
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys

/-- Finite-volume input to the last step of the spatial argument. It uses
the same rotation for the energy and the charge estimates and only asks
for the distribution of vacancies after rotation. -/
def RotatedAt (d : Dim) (L : ℕ) [NeZero L] (U ν ε ℓ : ℝ) (q : ℕ) (E : ℝ) : Prop :=
  ∃ (B : Rotation d L) (Z : Perturbation d) (C u r s δ : ℝ),
    0 < U ∧ 4*C ≤ U ∧ B.Preserves ∧ B.Residual U ∧ B.Projected U Z ∧
    Commute (D d L) B.W ∧ B.Removal C ∧
    0 ≤ r ∧ 0 < s ∧ 0 ≤ δ ∧
    u - r ≤ ε * (rhoStarConst d * ℓ ^ d.toNat) ∧
    (1-ν) * (rhoStarConst d * ℓ ^ d.toNat) ≤ u + r ∧
    (δ/s)^2 ≤ E ∧
    (q:ℝ)^d.toNat * (4 * remainder U / U) ≤ E * s ∧
    (∀ z : V d L, ∀ y : Vec d L,
      ‖B.Y.symm (diagOp (centered (d := d) q z u) y) -
      diagOp (centered (d := d) q z u) (B.Y.symm y)‖ ≤ δ * ‖y‖) ∧
    ∀ h ≤ torusSites d L, (h : ℝ) ≤ edge d U ν * torusSites d L →
    ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U) (sectorH d L h) ψ →
    (∑ z : V d L, eventMass (B.Y ψ) (fun X => vacantCount (d := d) q z X - u) (r+s+s)) ≤
      Fintype.card (V d L) * E

theorem dressed_of_rotated {d : Dim} {L : ℕ} [NeZero L] {U ν ε ℓ E : ℝ} {q : ℕ}
    (hq : q ≤ L) (h : RotatedAt d L U ν ε ℓ q E) : DressedAt d L U ν ε ℓ q E := by
  obtain ⟨B,Z,C,u,r,s,δ,hp,hU,hy,hr,he,hw,hd,hr0,hs,hδ,hl,hu,hgap,hqv,hc,hrot⟩ := h
  refine ⟨B.Y,u,r,s,δ,hr0,hs,hδ,hl,hu,hgap,hc,?_⟩
  intro h hh hρ ψ hg
  refine ⟨hrot h hh hρ ψ hg,?_⟩
  rw [replacement_sum (d := d) (B.Y ψ) u hq]
  have hN : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  rw [hN]
  calc
    _ ≤ (q:ℝ)^d.toNat * (4 * (torusSites d L * remainder U) / U) :=
      mul_le_mul_of_nonneg_left (dressed_doubles hp hU hy hr he hw hd hh hg) (by positivity)
    _ = torusSites d L * ((q:ℝ)^d.toNat * (4 * remainder U / U)) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hqv (Nat.cast_nonneg _)

def RotatedLaw (d : Dim) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → ν < 1 → 0 < ε → ε < 1 →
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∀ t ∈ Set.Icc t₀ (Real.exp (exponent U)),
    ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧ ℓ * polaronR d U = q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
        RotatedAt d L U ν ε ℓ q (spatialError C U ℓ)

theorem space_of_rotated {d : Dim} (h : RotatedLaw d) : SpaceLaw d := by
  apply space_of_dressed
  intro ν ε hn hn' he he'
  obtain ⟨C,t₀,hC,ht⟩ := h ν ε hn hn' he he'
  refine ⟨C,t₀,hC,?_⟩
  filter_upwards [ht] with U hu
  intro t ht
  obtain ⟨ℓ,hl,q,hq,heq,hL⟩ := hu t ht
  refine ⟨ℓ,hl,q,hq,heq,?_⟩
  filter_upwards [hL] with L hlarge
  intro inst htor hqL
  exact dressed_of_rotated hqL (hlarge htor hqL)

end FixedU
