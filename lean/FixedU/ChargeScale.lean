-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SpatialMean
public import FixedU.Price
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

lemma radius_identity (d : Dim) {U : ℝ} (hp : 0 < U) :
    polaronR d U ^ 2 * polaronR d U ^ d.toNat = U / 4 := by
  have h := scale_law d (show 0 < exchangeJ U by unfold exchangeJ; positivity)
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U,exchangeJ] at h
  field_simp at h
  linarith only [h]

lemma radius_order (d : Dim) {U : ℝ} (hu : 4 ≤ U) :
    polaronR .d3 U ≤ polaronR d U := by
  have hp : 0 < U := by linarith
  apply Real.rpow_le_rpow_of_exponent_ge (show 0 < exchangeJ U by unfold exchangeJ; positivity)
    (show exchangeJ U ≤ 1 by exact (div_le_one hp).mpr hu)
  cases d <;> norm_num [Dim.toReal]

theorem charge_scale (d : Dim) {C a : ℝ} (hc : 0 < C) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ U : ℝ in atTop, ∀ ℓ : ℝ, 1 ≤ ℓ →
      ∀ q : ℕ, ℓ * polaronR d U = q →
        let s := a * ℓ^d.toNat
        let δ := C / U * (q:ℝ)^d.toNat
        (δ / s)^2 ≤ spatialError B U ℓ ∧
        (q:ℝ)^d.toNat * (4 * remainder U / U) ≤ spatialError B U ℓ * s := by
  let B := (C/(4*a))^2 + 1/a
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),long_scale.eventually_ge_atTop 1] with U hu hr
  intro ℓ hℓ q heq s δ
  let R := polaronR d U
  let r := polaronR .d3 U
  have hR : r ≤ R := radius_order d hu
  have h1 : 1 ≤ R := hr.trans hR
  have hp : 0 < U := by linarith
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hR0 := hr0.trans_le hR
  have hl := zero_lt_one.trans_le hℓ
  have hs : 0 < s := by unfold s; positivity
  have hx : R^2 * R^d.toNat = U/4 := radius_identity d hp
  have hy : (q:ℝ)^d.toNat = ℓ^d.toNat * R^d.toNat := by rw [← heq,mul_pow]
  have hz : 0 < remainder U := Real.exp_pos _
  have hd : δ/s = C / (4*a) / R^2 := by
    unfold δ s
    rw [hy]
    field_simp
    linarith only [hx]
  constructor
  · rw [hd,div_pow]
    calc
      _ ≤ B / r^2 := by
        have hn : (C / (4*a))^2 ≤ B := le_add_of_nonneg_right (by positivity)
        refine (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ (R^2)^2)).trans
          (div_le_div_of_nonneg_left hB.le (by positivity) ?_)
        exact (pow_le_pow_left₀ hr0.le hR 2).trans (le_self_pow₀ (one_le_pow₀ h1) (by decide))
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hB.le
  · have he : 1/a * remainder U ≤ spatialError B U ℓ := by
      have hx : 1/a ≤ B := le_add_of_nonneg_left (sq_nonneg _)
      have hrest : remainder U ≤ ℓ^2*U*remainder U :=
        le_mul_of_one_le_left hz.le (one_le_mul_of_one_le_of_one_le
          (one_le_pow₀ hℓ) (by linarith))
      unfold spatialError
      refine mul_le_mul hx ?_ hz.le hB.le
      exact hrest.trans ((le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
    apply le_trans _ (mul_le_mul_of_nonneg_right he hs.le)
    rw [hy]
    have hlower : R^d.toNat * 4 ≤ U := by
      nlinarith only [hx,mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) h1)
        (by positivity : 0 ≤ R^d.toNat)]
    unfold s
    field_simp
    linarith

end FixedU
