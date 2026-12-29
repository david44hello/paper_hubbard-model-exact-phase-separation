-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarCombined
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
variable {L p l r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}
    {J : PlanarReplacements T} {Z : Region .d2 L}
variable {cost : Sites .d2 L → Fin T.n → ℝ}
    {K : Cells .d2 L (polaronR .d2 U) w}

lemma planar_interface_positive {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) :
    0 < interface .d2 b s c := by unfold interface; positivity

lemma planar_gains_small (hu : 0 < U) (hr : 1 ≤ polaronR .d2 U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hT : 0 < cT) (hp : 0 < cp)
    (h₂ : 1 ≤ C₂) (hC : 0 ≤ C)
    (h₁ : 220 * labelPenalty b * δ₁ ≤ 1)
    (hδ : earningRate cT c₀ * δ₂ * collarFactor .d2 G.M ≤
      interface .d2 b 1 (gainConstant cT cp))
    (hs : 1 ≤ G.scale U 0)
    (hs' : 166500 * cT * cp * planeHotFactor C C₂ ≤ G.scale U 0)
    (hU : 32 * cT * cp * labelPenalty b ≤ rhoStarConst .d2 * U) :
    G.PlanarGainRates U b C₂ C cp cT c₀ δ₁ δ₂ := by
  let v := G.scale U 0
  have hv : 0 < v := zero_lt_one.trans_le hs
  have hx : G.planeShareRate U b cp ≤ cp*v^1 := by
    unfold v
    rw [G.scale_base]
    exact G.planar_unit_le (polaronR_pos .d2 hu) hb hp
  have h₀ := mul_le_mul_of_nonneg_left hx (show 0 ≤ cT/4 by positivity)
  have hρ := Sec1.rhoStarConst_pos .d2
  have hh := zero_le_one.trans (planar_hot_factor_one hC (zero_le_one.trans h₂))
  refine ⟨h₁,?_,?_,hδ.trans ?_⟩
  · refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₀ (label_penalty_pos hb.1).le)
      (mul_pos hρ (pow_pos hv 2)).le).trans ?_
    have h' : 32*cT*cp*labelPenalty b ≤ rhoStarConst .d2 * (polaronR .d2 U^2 * U) * v :=
      hU.trans ((mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hu.le (one_le_pow₀ hr)) hρ.le).trans
        (le_mul_of_one_le_right (by positivity) hs))
    rw [div_le_iff₀ (mul_pos hρ (pow_pos hv 2))]
    linarith only [mul_le_mul_of_nonneg_right h' hv.le]
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀
      (div_nonneg hh (pow_pos hv 2).le)) (by norm_num : (0:ℝ) ≤ 333000)).trans ?_
    change cT/4 * (cp*v^1) * (planeHotFactor C C₂ / v^2) * 333000 ≤ 1/2
    rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (pow_pos hv 2)]
    change 166500*cT*cp*planeHotFactor C C₂ ≤ v at hs'
    linarith only [mul_le_mul_of_nonneg_right hs' hv.le]
  have hb' := hb.1
  unfold interface gainConstant
  gcongr

lemma planar_cost_pair {L : ℕ} [NeZero L] {r : ℕ} (G : Layout .d2 L) (s : G.Record)
    {a a' k k' k₀ c : ℝ} (hu : 0 < U) (z : Sites .d2 L → ℝ) (hz : ∀ x, 0 ≤ z x)
    (hw : (a+a') * (1/w+b) ≤ priceTarget .d2 b c) (hk : k+k' ≤ k₀) :
    collarPayment .d2 ((G.q:ℝ)/polaronR .d2 U) w b a k (G.boundarySet s r) z +
    collarPayment .d2 ((G.q:ℝ)/polaronR .d2 U) w b a' k' (G.boundarySet s r) z ≤
    G.chargePrice s r U (priceTarget .d2 b c) k₀ z := by
  have hs := G.positive_scale hu 0
  rw [← G.scale_base]
  unfold collarPayment chargePrice
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw
    (pow_pos hs (Dim.d2.toNat-1)).le) (Nat.cast_nonneg (α := ℝ) (G.boundarySet s r).card)
  have h₂ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hs.le)
    (Finset.sum_nonneg (s := G.boundarySet s r) fun x _ => hz x)
  rw [add_div] at h₂
  linarith only [h₁,h₂]

lemma planar_collar_nonnegative {a k : ℝ} (hw : 0 < w) (hb : 0 < b) (hR : 0 < R)
    (ha : 0 ≤ a) (hk : 0 ≤ k) {z : Sites .d2 L → ℝ} (hz : ∀ x, 0 ≤ z x)
    (S : Region .d2 L) :
    0 ≤ collarPayment .d2 ((G.q:ℝ)/R) w b a k S z := by
  have := Finset.sum_nonneg (s := S) fun x _ => hz x
  unfold collarPayment
  positivity

end ExactHubbard.Layout
