-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CombinedGain
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {t : Draw .d3 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ}
variable {a z : Sites .d3 L} {U c₅ C : ℝ} {ψ : Vec .d3 L} {π : Law (Region .d3 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}
    {J : Replacements T} {Z : Region .d3 L}
variable {cost : Sites .d3 L → Fin T.n → ℝ}
    {K : Cells .d3 L (polaronR .d3 U) w}

lemma interface_positive {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    0 < interface .d3 b s c := by unfold interface; positivity

lemma gains_small (hu : 0 < U) (hr : 1 ≤ polaronR .d3 U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C)
    (h₁ : 220 * labelPenalty b * δ₁ ≤ 1)
    (hδ : earningRate cT c₀ * δ₂ * collarFactor .d3 G.M ≤
      interface .d3 b 1 (gainConstant cT cp))
    (hs : 1 ≤ G.scale U 0)
    (hs' : 166500 * cT * cp * hotFactor C C₂ ≤ G.scale U 0)
    (hU : 32 * cT * cp * labelPenalty b ≤ rhoStarConst .d3 * U) :
    G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂ := by
  let v := G.scale U 0
  have hv : 0 < v := zero_lt_one.trans_le hs
  have hx : G.shareRate U b cp ≤ cp*v^2 := by
    unfold v
    rw [G.scale_base]
    exact G.unit_le hb hp
  have h₀ := mul_le_mul_of_nonneg_left hx (show 0 ≤ cT/4 by positivity)
  have hρ := Sec1.rhoStarConst_pos .d3
  have hh := zero_le_one.trans (hot_factor_one hC (zero_le_one.trans h₂))
  refine ⟨h₁,?_,?_,hδ.trans ?_⟩
  · refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ (label_penalty_pos hb.1).le)
      (mul_pos hρ (pow_pos hv 3)).le).trans ?_
    have h' : 32*cT*cp*labelPenalty b ≤ rhoStarConst .d3 * (polaronR .d3 U^2 * U) * v :=
      hU.trans ((mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hu.le (one_le_pow₀ hr)) hρ.le).trans
        (le_mul_of_one_le_right (by positivity) hs))
    rw [div_le_iff₀ (mul_pos hρ (pow_pos hv 3))]
    linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg v)]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
      (div_nonneg hh (pow_pos hv 3).le)) (by norm_num : (0:ℝ) ≤ 333000)).trans ?_
    change cT/4 * (cp*v^2) * (hotFactor C C₂ / v^3) * 333000 ≤ 1/2
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hv 3)]
    change 166500*cT*cp*hotFactor C C₂ ≤ v at hs'
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg v)]
  have hb' := hb.1
  unfold interface gainConstant
  gcongr

lemma cost_pair {L : ℕ} [NeZero L] {r : ℕ} (G : Layout .d3 L) (s : G.Record)
    {a a' k k' k₀ c : ℝ} (hu : 0 < U) (z : Sites .d3 L → ℝ) (hz : ∀ x, 0 ≤ z x)
    (hw : (a+a') * (1/w+b) ≤ priceTarget .d3 b c) (hk : k+k' ≤ k₀) :
    collarPayment .d3 ((G.q:ℝ)/polaronR .d3 U) w b a k (G.boundarySet s r) z +
    collarPayment .d3 ((G.q:ℝ)/polaronR .d3 U) w b a' k' (G.boundarySet s r) z ≤
    G.chargePrice s r U (priceTarget .d3 b c) k₀ z := by
  have hs := G.positive_scale hu 0
  rw [← G.scale_base]
  unfold collarPayment chargePrice
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (pow_pos hs (Dim.d3.toNat-1)).le) (Nat.cast_nonneg (α := ℝ) (G.boundarySet s r).card)
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hs.le)
    (Finset.sum_nonneg (s := G.boundarySet s r) fun x _ => hz x)
  rw [add_div] at h₂
  linarith only [h₁,h₂]

lemma collar_nonnegative {a k : ℝ} (hw : 0 < w) (hb : 0 < b) (hR : 0 < R)
    (ha : 0 ≤ a) (hk : 0 ≤ k) {z : Sites .d3 L → ℝ} (hz : ∀ x, 0 ≤ z x)
    (S : Region .d3 L) :
    0 ≤ collarPayment .d3 ((G.q:ℝ)/R) w b a k S z := by
  have := Finset.sum_nonneg (s := S) fun x _ => hz x
  unfold collarPayment
  positivity

end ExactHubbard.Layout
