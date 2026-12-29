-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowSurface
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {z ρ p v q V D η t m e f F G H C U R P a b B L K : ℝ}

/-- Combine the volume, charge, defect and area estimates before
choosing the final interface coefficient. Here m is the slope gap,
P the contour payment and D the unscaled number of nearby doublons. -/
lemma sparse_algebra
    (hρ : 0 < ρ) (hV : 0 ≤ V) (hm : 0 ≤ m) (hc : 0 < C) (hz : 0 < z)
    (he : 0 ≤ e) (hd : 0 ≤ D)
    (hv : V - G * P ≤ v)
    (hq : q ≤ ρ/3 * V + (F * P + 2*D))
    (ht : t ≤ F * P + 2*D)
    (ha : a ≤ H * P)
    (hl : -p*v + m*(ρ*v-q) - C/z*t - C*e*L*a - K - η ≤ f)
    (hL : 0 ≤ L)
    (hfee : m*ρ*G + (m+C/z)*F + C*e*L*H ≤ B)
    (hD : 2*(m+C/z) ≤ R^2 * U / 128) (hP : 0 ≤ P) :
    -p*v + (m*ρ/2)*V - K - η ≤ f + B*P + R^2*U*D/128 := by
  have hmc := div_pos hc hz
  linarith only [hl,mul_le_mul_of_nonneg_left hv (mul_nonneg hm hρ.le),
    mul_le_mul_of_nonneg_left hq hm,mul_le_mul_of_nonneg_left ht hmc.le,
    mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ C*e*L),
    mul_le_mul_of_nonneg_right hfee hP,mul_le_mul_of_nonneg_right hD hd,
    mul_nonneg (mul_nonneg hm hρ.le) hV]

def sparseFactor (d : Dim) (C : ℝ) :=
  rhoStarConst d * collarFactor d 10 +
  (1+C) * collarFactor d 14 * (rhoStarConst d / 6) +
  C * (1+rhoStarConst d) * collarFactor d 13

lemma sparse_factor_pos (d : Dim) (hc : 0 < C) : 0 < sparseFactor d C := by
  have hr := Sec1.rhoStarConst_pos d
  unfold sparseFactor collarFactor
  positivity

lemma sparse_fee (d : Dim) (hc : 0 < C) (hb : 0 < b) (hz : 0 < z)
    (hm : m ≤ 1/z) (he : e ≤ b) :
    m*lower d b*(collarFactor d 10*z^d.toNat) + (m+C/z)*lowFee d b z +
      C*(e+lower d b)*z^(d.toNat-1)*collarFactor d 13 ≤
      sparseFactor d C * b * z^(d.toNat-1) := by
  have hr := Sec1.rhoStarConst_pos d
  have h₁ : 0 ≤ lower d b * (collarFactor d 10*z^d.toNat) := by
    unfold lower collarFactor; positivity
  have h₂ : 0 ≤ lowFee d b z := by unfold lowFee lower collarFactor; positivity
  have h₃ : 0 ≤ C * z^(d.toNat-1) * collarFactor d 13 := by unfold collarFactor; positivity
  calc
    _ ≤ 1/z*lower d b*(collarFactor d 10*z^d.toNat) + (1/z+C/z)*lowFee d b z +
        C*(b+lower d b)*z^(d.toNat-1)*collarFactor d 13 := by
      linarith only [mul_le_mul_of_nonneg_right hm h₁,mul_le_mul_of_nonneg_right hm h₂,
        mul_le_mul_of_nonneg_right he h₃]
    _ = _ := by
      have hpow : z^d.toNat = z^(d.toNat-1)*z := by
        rw [← pow_succ,Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ d.toNat)]
      unfold lowFee sparseFactor lower
      rw [hpow]
      field_simp

lemma sparse_D_price (hm : m ≤ 1/z) (hz : 1 ≤ z) (hc : 0 < C) (hr : 1 ≤ R)
    (hu : 256*(1+C) ≤ U) : 2*(m+C/z) ≤ R^2*U/128 := by
  have hp : 0 ≤ U := by linarith only [hu,hc]
  linarith only [hm,div_le_self (by norm_num : (0:ℝ) ≤ 1) hz, div_le_self hc.le hz,hu,
    le_mul_of_one_le_left hp (one_le_pow₀ (n := 2) hr)]

end ExactHubbard.Layout
