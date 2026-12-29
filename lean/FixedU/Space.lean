-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SpatialTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

/-- The estimates still required in the dressed basis. The unitary, middle
interval and margins work for the entire sector range. The second sum is
the contribution of sites with two electrons. The first counts empty sites
in the transformed vector, as after replacing the double occupations. -/
def DressedAt (d : Dim) (L : ℕ) [NeZero L] (U ν ε ℓ : ℝ) (q : ℕ) (E : ℝ) : Prop :=
  ∃ (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (u r s δ : ℝ),
    0 ≤ r ∧ 0 < s ∧ 0 ≤ δ ∧
    u - r ≤ ε * (rhoStarConst d * ℓ ^ d.toNat) ∧
    (1-ν) * (rhoStarConst d * ℓ ^ d.toNat) ≤ u + r ∧
    (δ/s)^2 ≤ E ∧
    (∀ z : V d L, ∀ y : Vec d L,
      ‖Y.symm (diagOp (centered (d := d) q z u) y) -
      diagOp (centered (d := d) q z u) (Y.symm y)‖ ≤ δ * ‖y‖) ∧
    ∀ h ≤ torusSites d L, (h : ℝ) ≤ edge d U ν * torusSites d L →
    ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U) (sectorH d L h) ψ →
    (∑ z : V d L, eventMass (Y ψ) (fun X => vacantCount (d := d) q z X - u) (r+s+s)) ≤
      Fintype.card (V d L) * E ∧
    (∑ z : V d L, countMean (Y ψ) (centered (d := d) q z u)
      (fun X => vacantCount (d := d) q z X - u)) ≤ Fintype.card (V d L) * E * s

theorem fraction_of_dressed {U ν ε ℓ E : ℝ} {q h : ℕ} {ρ : Op d L}
    (hd : DressedAt d L U ν ε ℓ q E) (he : E ≤ ε/6)
    (hh : h ≤ torusSites d L) (hρ : (h : ℝ) ≤ edge d U ν * torusSites d L)
    (hg : IsHubbardGround d L U h ρ) (O : SetOfSites d L) (hO : O.Nonempty) :
    ∃ z : V d L, fraction (d := d) ρ ν ε ℓ q O z ≤ ε := by
  obtain ⟨Y,u,r,s,δ,hr,hs,hδ,hl,hu,hle,hc,hd⟩ := hd
  apply mixed_translate hg _ O hO
  intro ψ hψ
  obtain ⟨h1,h2⟩ := hd h hh hρ ψ hψ
  have hall (z : V d L) := one_cube (d := d) ψ (Y ψ) Y.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ν ε ℓ q z u r s δ hr hs hδ hl hu (by rw [Y.norm_map, hψ.2.1])
    (Y.symm_apply_apply ψ) (fun y => (Y.symm.norm_map y).le) (hc z)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ => hall z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hm := (div_le_iff₀ hs).mpr h2
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card (V d L))
  linarith only [hsum,h1,hm,mul_le_mul_of_nonneg_left hle hn,
    mul_le_mul_of_nonneg_left he hn]

/-- Scale selection and the quantitative estimates before returning to the
original Hubbard state. The constant is uniform in the target side and U. -/
def DressedLaw (d : Dim) : Prop :=
  ∀ ν ε : ℝ, 0 < ν → ν < 1 → 0 < ε → ε < 1 →
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ᶠ U : ℝ in atTop,
    ∀ t ∈ Set.Icc t₀ (Real.exp (exponent U)),
    ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧ ℓ * polaronR d U = q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
        DressedAt d L U ν ε ℓ q (spatialError C U ℓ)

/-- Theorem 1.3 conditional on the dressed-state estimates. -/
theorem space_of_dressed (h : DressedLaw d) : SpaceLaw d := by
  intro ν ε hn hn' he he'
  obtain ⟨C,t₀,hC,ht⟩ := h ν ε hn hn' he he'
  obtain ⟨b,hb,hb'⟩ := spatial_small hC (show 0 < ε/6 by positivity)
  refine ⟨max t₀ b, lt_max_of_lt_right hb, ?_⟩
  filter_upwards [ht,hb'] with U hu hu'
  intro t ht
  obtain ⟨ℓ,hℓ,q,hq,heq,hL⟩ := hu t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have hsmall := hu' t ⟨(le_max_right _ _).trans ht.1,ht.2⟩ ℓ hℓ
  refine ⟨ℓ,hℓ,q,hq,heq,?_⟩
  filter_upwards [hL] with L hlarge
  intro inst htor hqL h hh hρ ρ hg O hO
  exact fraction_of_dressed (hlarge htor hqL) hsmall hh hρ hg O hO.1

end FixedU
