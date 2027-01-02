-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SquareTJ.SurfaceCrude
public import WeakExchange.GlueCost
import Mathlib

/-!
# Section 6 & Proposition 6.1 (`h:prop:G2`): Joining two states in two dimensions

Formalizes the 2D modifications (1)–(6) of **Proposition 6.1 (`h:prop:G2`)** of [K]:
1. `gamma2D`: planar cube charge `γ₂(Q) = β(Q) + (K_{5Q} - C₂ s₁²)_+ + (D_Q)_+`.
2. `glueCost2D`: planar per-cube boundary cost with `s₁` in place of `s₁²` and the extra
   reference-state excess density `C_w ν_D(Φ) s₁`.
3. `hot_shell_geom_sum_2D`: Item (5) 2D box-removal geometric series `∑ 2^{-4m} 2^m ≤ 8/7`.
4. `crude2_absorb_into_gamma2D`: Item (6) converts Proposition 5.5 (`h:prop:crude2`) using
   `n_{5Q} ≤ C (K_{5Q} + s₁²)` and `ζ = c₀ / w` into
   `(C₁ / w) s₁ + (C_w / s₁) min(γ₂(Q), s₁²)`.
5. `prop_6_1_joining2D_assembly`: assembles the full Proposition 6.1 lower bound on `E[E_I(Ψ)]`.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.Joining2D

open WeakExchange
open scoped BigOperators

/-- Planar cube charge `γ₂(Q) = β(Q) + (K_{5Q} - C₂ s₁²)_+ + (D_Q)_+` from Section 6. -/
def gamma2D (C₂ s₁ β K5Q DQ : ℝ) : ℝ :=
  β + max 0 (K5Q - C₂ * s₁ ^ 2) + max 0 DQ

lemma gamma2D_nonneg {C₂ s₁ β K5Q DQ : ℝ} (hβ : 0 ≤ β) : 0 ≤ gamma2D C₂ s₁ β K5Q DQ := by
  unfold gamma2D
  linarith [le_max_left (0 : ℝ) (K5Q - C₂ * s₁ ^ 2), le_max_left (0 : ℝ) DQ]

/-- Planar Proposition 6.1 per-cube boundary cost for `Q ∈ Q_O`. -/
def glueCost2D (s₁ w C₁ Cw ν_empty ν_b ν_D V_empty γ : ℝ) : ℝ :=
  (C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D) * s₁ +
    (C₁ / s₁) * V_empty + (Cw / s₁) * min γ (s₁ ^ 2)

/-- **Item (5) of Proposition 6.1**: in `d = 2`, there are at most `C_ε 2^m` boxes at distance
`4 - v ~ 2^{-m}` from a unit cube, and `∑_{m=0}^{N} 2^{-4m} * 2^m = ∑ 8^{-m} ≤ 8/7`. -/
theorem hot_shell_geom_sum_2D (N : ℕ) :
    ∑ m ∈ Finset.range N, ((2 : ℝ) ^ m)⁻¹ ^ 4 * (2 : ℝ) ^ m ≤ 8 / 7 := by
  have hterm : ∀ m : ℕ, ((2 : ℝ) ^ m)⁻¹ ^ 4 * (2 : ℝ) ^ m = ((1 / 8 : ℝ)) ^ m := by
    intro m
    have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [one_div, inv_pow, inv_pow]
    have h8 : (8 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
    rw [h8]
    field_simp [h2.ne']
  simp_rw [hterm]
  rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
  have heq : ((1 / 8 : ℝ) ^ N - 1) / (1 / 8 - 1) = (8 / 7 : ℝ) * (1 - (1 / 8 : ℝ) ^ N) := by ring
  have hnn : 0 ≤ (1 / 8 : ℝ) ^ N := by positivity
  linarith

/-- **Item (6) of Proposition 6.1 (`R² q_Q` absorption into `γ₂(Q)`)**:
given `E[R² q_Q] ≤ (C_q / s₁) * ((ζ + ε_R) * (K_{5Q} + n_{5Q}) + ζ⁻¹ * (D_Q)_+)`,
`n_{5Q} ≤ C_n * (K_{5Q} + s₁²)`, `ζ = c₀ / w`, `ε_R ≤ ζ`, and `c₀ ≤ 1`:
`E[R² q_Q] ≤ (C_q * c₀ * 2 * (1 + C_n) * (C₂ + 1) / w) * s₁ + ((2 * C_q * (1 + C_n) + C_q / ζ) / s₁) * ((K_{5Q} - C₂ s₁²)_+ + (D_Q)_+)`. -/
theorem crude2_absorb_into_gamma2D
    {s₁ w c₀ ζ ε_R C_q C_n C₂ K5Q n5Q DQ R2qQ : ℝ}
    (hs₁ : 0 < s₁) (hw : 1 ≤ w) (hc0 : 0 < c₀) (hc0_1 : c₀ ≤ 1)
    (hζ : ζ = c₀ / w) (hε0 : 0 ≤ ε_R) (hε : ε_R ≤ ζ)
    (hCq : 0 ≤ C_q) (hCn : 0 ≤ C_n) (hC2 : 0 ≤ C₂)
    (hK : 0 ≤ K5Q) (hn0 : 0 ≤ n5Q) (hn : n5Q ≤ C_n * (K5Q + s₁ ^ 2))
    (hcrude : R2qQ ≤ (C_q / s₁) * ((ζ + ε_R) * (K5Q + n5Q) + ζ⁻¹ * max 0 DQ)) :
    R2qQ ≤
      (2 * C_q * (1 + C_n) * (C₂ + 1) / w) * s₁ +
      ((2 * C_q * (1 + C_n) + C_q * w / c₀) / s₁) *
        (max 0 (K5Q - C₂ * s₁ ^ 2) + max 0 DQ) := by
  have hwpos : 0 < w := by linarith
  have hζpos : 0 < ζ := by rw [hζ]; positivity
  have hζ_le1 : ζ ≤ 1 := by rw [hζ]; exact (div_le_one hwpos).mpr (hc0_1.trans hw)
  have hKn : K5Q + n5Q ≤ (1 + C_n) * (K5Q + s₁ ^ 2) := by nlinarith
  have hKsplit : K5Q ≤ max 0 (K5Q - C₂ * s₁ ^ 2) + C₂ * s₁ ^ 2 := by
    linarith [le_max_right (0 : ℝ) (K5Q - C₂ * s₁ ^ 2)]
  have hKn2 : K5Q + n5Q ≤
      (1 + C_n) * (max 0 (K5Q - C₂ * s₁ ^ 2) + (C₂ + 1) * s₁ ^ 2) := by
    have h1 : K5Q + s₁ ^ 2 ≤ max 0 (K5Q - C₂ * s₁ ^ 2) + (C₂ + 1) * s₁ ^ 2 := by linarith
    exact hKn.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h1 : (ζ + ε_R) * (K5Q + n5Q) ≤
      (2 * ζ) * ((1 + C_n) * (max 0 (K5Q - C₂ * s₁ ^ 2) + (C₂ + 1) * s₁ ^ 2)) := by
    exact mul_le_mul (by linarith) hKn2 (by linarith) (by positivity)
  have h2 : 2 * ζ * (1 + C_n) * (C₂ + 1) * s₁ ^ 2 ≤
      (2 * (1 + C_n) * (C₂ + 1) / w) * s₁ ^ 2 := by
    have hζw : ζ ≤ 1 / w := by rw [hζ]; exact div_le_div_of_nonneg_right hc0_1 hwpos.le
    have hnn : 0 ≤ 2 * (1 + C_n) * (C₂ + 1) * s₁ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hζw hnn
    have hl : 2 * ζ * (1 + C_n) * (C₂ + 1) * s₁ ^ 2 = ζ * (2 * (1 + C_n) * (C₂ + 1) * s₁ ^ 2) := by ring
    have hr : (2 * (1 + C_n) * (C₂ + 1) / w) * s₁ ^ 2 = (1 / w) * (2 * (1 + C_n) * (C₂ + 1) * s₁ ^ 2) := by ring
    linarith
  have h3 : 2 * ζ * (1 + C_n) * max 0 (K5Q - C₂ * s₁ ^ 2) ≤
      2 * (1 + C_n) * max 0 (K5Q - C₂ * s₁ ^ 2) := by
    have hnn : 0 ≤ 2 * (1 + C_n) * max 0 (K5Q - C₂ * s₁ ^ 2) :=
      mul_nonneg (by positivity) (le_max_left 0 _)
    have hmul := mul_le_mul_of_nonneg_right hζ_le1 hnn
    have hl : 2 * ζ * (1 + C_n) * max 0 (K5Q - C₂ * s₁ ^ 2) =
        ζ * (2 * (1 + C_n) * max 0 (K5Q - C₂ * s₁ ^ 2)) := by ring
    linarith
  have hζinv : ζ⁻¹ = w / c₀ := by rw [hζ, inv_div]
  have hinner : (ζ + ε_R) * (K5Q + n5Q) + ζ⁻¹ * max 0 DQ ≤
      (2 * (1 + C_n) * (C₂ + 1) / w) * s₁ ^ 2 +
      (2 * (1 + C_n) + w / c₀) * (max 0 (K5Q - C₂ * s₁ ^ 2) + max 0 DQ) := by
    have hK_nn : 0 ≤ max 0 (K5Q - C₂ * s₁ ^ 2) := le_max_left 0 _
    have hD_nn : 0 ≤ max 0 DQ := le_max_left 0 _
    rw [hζinv]
    nlinarith [h1, h2, h3, show 0 ≤ w / c₀ by positivity, show 0 ≤ 2 * (1 + C_n) by positivity]
  have hmul := mul_le_mul_of_nonneg_left hinner (div_nonneg hCq hs₁.le)
  refine hcrude.trans (hmul.trans (le_of_eq ?_))
  field_simp [hs₁.ne', hwpos.ne', hc0.ne']

/-- **Proposition 6.1 (`h:prop:G2`) assembly**:
if `E[E_I(Ψ)] ≥ -p_L E|I| - ε |Λ| - ∑_{Q ∈ Q_O} glueCost2D(...)`, then rewriting the
constant-per-cube term gives the exact statement of Proposition 6.1 with `n_O = Q_O.card`. -/
theorem prop_6_1_joining2D_assembly {ι : Type*} (QO : Finset ι)
    {EI pL volI eps volLam s₁ w C₁ Cw ν_empty ν_b ν_D : ℝ}
    {V_empty γ : ι → ℝ}
    (hbound : -pL * volI - eps * volLam -
        ∑ Q ∈ QO, glueCost2D s₁ w C₁ Cw ν_empty ν_b ν_D (V_empty Q) (γ Q) ≤ EI) :
    -pL * volI - eps * volLam -
      (C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D) * s₁ * (QO.card : ℝ) -
      (C₁ / s₁) * (∑ Q ∈ QO, V_empty Q) -
      (Cw / s₁) * (∑ Q ∈ QO, min (γ Q) (s₁ ^ 2)) ≤ EI := by
  have hsum : ∑ Q ∈ QO, glueCost2D s₁ w C₁ Cw ν_empty ν_b ν_D (V_empty Q) (γ Q) =
      (C₁ / w + C₁ * ν_empty + Cw * ν_b + Cw * ν_D) * s₁ * (QO.card : ℝ) +
      (C₁ / s₁) * (∑ Q ∈ QO, V_empty Q) +
      (Cw / s₁) * (∑ Q ∈ QO, min (γ Q) (s₁ ^ 2)) := by
    unfold glueCost2D
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith [hbound, hsum]

end SquareTJ.Joining2D
