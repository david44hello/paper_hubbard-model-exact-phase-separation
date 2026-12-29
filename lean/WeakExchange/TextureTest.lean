-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TexturePrice
public import WeakExchange.TextureWalls
public import WeakExchange.FixedSchedule
import Mathlib

/-! # The potential test at the physical cell length -/

@[expose] public section
noncomputable section
namespace WeakExchange.Texture
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin HubbardTexture
open MeasureTheory Classical

open Filter FixedShift Outside FixedWeak
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardCoexistence.Phys.Plaquette

private lemma scale {δ D R : ℝ} (hd : 0 < δ) (hR : 0 ≤ R)
    (ht : 1 ≤ Exterior.root R) (hdt : D/δ ≤ Exterior.root R) :
    R^2*(D/(Exterior.side R:ℝ)^5) ≤ δ := by
  let t := Exterior.root R
  have hl : t^9 ≤ (Exterior.side R:ℝ) := (Exterior.ceil_bounds ht 9).1
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hl0 := lt_of_lt_of_le (by positivity : 0 < t^9) hl
  have hd' : D ≤ t*δ := (div_le_iff₀ hd).mp hdt
  have hi : R^2*t ≤ (Exterior.side R:ℝ)^5 := by
    calc R^2*t = (t^20)^2*t := by rw [show t^20 = R from Exterior.root_pow hR]
         _ = t^41 := by ring
         _ ≤ t^45 := Exterior.power_drop ht (by decide)
         _ = (t^9)^5 := by ring
         _ ≤ _ := pow_le_pow_left₀ (by positivity) hl 5
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (Exterior.side R:ℝ)^5)]
  exact (mul_le_mul_of_nonneg_left hd' (sq_nonneg _)).trans
    (by rw [← mul_assoc,mul_comm _ δ]; exact mul_le_mul_of_nonneg_left hi hd.le)

private lemma price_arith {V G K P W O R δ D : ℝ} (hV : V ≤ (1+δ)*G + δ*K + D*P)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hO : P ≤ O) (hW : 0 ≤ W) (hd : 0 < δ)
    (hD : R^2*D ≤ δ) :
    R^2*alpha3*(V-(1+δ)*G) ≤ δ*(R^2*K+W+O) := by
  have ha : 0 ≤ alpha3 := by norm_num [alpha3]
  have hb : alpha3 ≤ 1 := by norm_num [alpha3]
  have h : R^2*(V-(1+δ)*G) ≤ δ*(R^2*K+W+O) := by
    linarith only [mul_le_mul_of_nonneg_left hV (sq_nonneg R),
      mul_le_mul_of_nonneg_right hD hP, mul_le_mul_of_nonneg_left hO hd.le,
      mul_nonneg hd.le hW]
  rw [mul_comm _ alpha3,mul_assoc]
  refine (mul_le_mul_of_nonneg_left h ha).trans ?_
  have ho := hP.trans hO
  exact mul_le_of_le_one_left (by positivity) hb

end WeakExchange.Texture
