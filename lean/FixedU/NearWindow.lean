-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.LocalCharge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {L q h : ℕ} [NeZero L] {U C m A a u r s E ν ε ℓ : ℝ}
variable {Z : Perturbation d} {B : Rotation d L}

/-- Energy slack used for cutting the torus open. This is per site. -/
def NearGround (U : ℝ) (h : ℕ) (ψ : Vec d L) : Prop :=
  ψ ∈ sectorH d L h ∧ ‖ψ‖ = 1 ∧
  expect (hubbardModelOp (torusGraph d.toNat L) U) ψ ≤
    rawH d L U h + remainder U * torusSites d L

theorem Physical.near_estimates (hw : Physical B Z U C)
    (hp : 0 < U) (hc : 4 * C ≤ U) (hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hg : NearGround (d := d) U h ψ) :
    expect (B.K U) (B.Y ψ) ≤ Z.F (exchangeJ U) L h + 3 * remainder U * torusSites d L ∧
    expect (D d L) (B.Y ψ) ≤ 6 * remainder U / U * torusSites d L := by
  have he := hw.energies hp hc h hh
  have hk := (abs_le.mp (B.error_bound U hw.residual hg.2.1)).1
  have h1 : expect (B.K U) (B.Y ψ) ≤ Z.F (exchangeJ U) L h +
      3 * remainder U * torusSites d L := by
    linarith only [hk,hg.2.2,(abs_le.mp he.2.2).2]
  refine ⟨h1,?_⟩
  have hb := he.2.1 (B.Y ψ) ((hw.preserves h hh ψ).mpr hg.1)
    (by rw [B.Y.norm_map,hg.2.1])
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [h1,hb]

theorem Physical.near_window (hw : Physical B Z U C) (ha : 0 ≤ A)
    (hp : 0 < U) (hc : 4 * C ≤ U) (hU : C + 2*d.toReal - m ≤ U)
    (hv : ProjectedWindow Z L q (exchangeJ U) m A
      (A * (a + remainder U) * torusSites d L) u r)
    (hh : h ≤ torusSites d L)
    (he : |Z.excess (exchangeJ U) L h - m * holeDensity d L h| ≤ remainder U)
    {ψ : Vec d L} (hg : NearGround (d := d) U h ψ) :
    windowWeight (d := d) q u r (B.Y ψ) ≤ A * (a + 5 * remainder U) * torusSites d L := by
  have ht := hw.window_bound ha hU hv hh _ ((hw.preserves h hh ψ).mpr hg.1)
  have hk := (hw.near_estimates hp hc hh hg).1
  have hn : 0 < (torusSites d L : ℝ) := by
    have := NeZero.pos L
    unfold torusSites
    positivity
  have hζ := (abs_le.mp he).2
  rw [Perturbation.excess,dite_eq_right (NeZero.ne L),holeDensity,← mul_div_assoc,← sub_div,
    div_le_iff₀ hn,HubbardCoexistence.excessY] at hζ
  rw [B.Y.norm_map,hg.2.1,one_pow,mul_one,mul_one] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hk ha,mul_le_mul_of_nonneg_left hζ ha]

/-- Spatial bound on divisible tori, with enough slack for a padded state. -/
theorem Physical.near_middle (hw : Physical B Z U C) (hm : SiteMotion B U C)
    (hp : 0 < U) (hc : 4 * C ≤ U) (hU : C + 2*d.toReal - m ≤ U)
    (hq : q ≤ L) (ha : 0 ≤ A) (hr : 0 ≤ r) (hs : 0 < s)
    (hl : u - r ≤ ε * (rhoStarConst d * ℓ ^ d.toNat))
    (hu : (1-ν) * (rhoStarConst d * ℓ ^ d.toNat) ≤ u + r)
    (hδ : (C/U * (q:ℝ)^d.toNat / s)^2 ≤ E)
    (hD : (q:ℝ)^d.toNat * (4 * remainder U / U) ≤ E * s)
    (hA : A * (a + 5 * remainder U) ≤ E)
    (hv : ProjectedWindow Z L q (exchangeJ U) m A
      (A * (a + remainder U) * torusSites d L) u (r+s+s))
    (hh : h ≤ torusSites d L)
    (he : |Z.excess (exchangeJ U) L h - m * holeDensity d L h| ≤ remainder U)
    {ψ : Vec d L} (hg : NearGround (d := d) U h ψ) (hC : 0 < C) :
    ∑ z : V d L, middle (d := d) (pureOp ψ) ν ε ℓ q z ≤ 8 * E * torusSites d L := by
  have h1 := (hw.near_window ha hp hc hU hv hh he hg).trans
    (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  have h2 := (hw.near_estimates hp hc hh hg).2
  have hall (z : V d L) := one_cube (d := d) ψ (B.Y ψ) B.Y.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ν ε ℓ q z u r s (C/U * (q:ℝ)^d.toNat) hr hs (by positivity) hl hu
    (by rw [B.Y.norm_map,hg.2.1]) (B.Y.symm_apply_apply ψ)
    (fun y => (B.Y.symm.norm_map y).le) (hm.cube_bound q hq z u)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ => hall z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hN : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  rw [replacement_sum (d := d) (B.Y ψ) u hq,hN] at hsum
  have h3 : (q:ℝ)^d.toNat * expect (D d L) (B.Y ψ) / s ≤ 2 * E * torusSites d L := by
    rw [div_le_iff₀ hs]
    have hη : 0 ≤ (q:ℝ)^d.toNat * (remainder U / U) * torusSites d L := by
      unfold remainder
      positivity
    rw [div_eq_mul_inv] at h2 hD hη
    linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (q:ℝ)^d.toNat),
      mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg (torusSites d L)),hη]
  unfold windowWeight at h1
  linarith only [hsum,h1,h3,mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (torusSites d L))]

end FixedU
