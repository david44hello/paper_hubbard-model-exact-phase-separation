-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DualArea
public import ExactHubbard.CubicNear
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore Coherent Absorb
variable {L r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
    {C R U μ a δ : ℝ} {ψ : Vec .d3 L} {B : Region .d3 L} {π : Law (Region .d3 L)}

def cubicWall (C : ℝ) := C * (1 + 1800 + 1800^2 + 4^2 + 12)

/-- Geometric errors are small per unit payment. The coefficient of the
unscaled count of double occupations is bounded separately. -/
structure CubicAllowance (M : ℕ) (a R U P width : ℝ) : Prop where
  scale : 1 ≤ width
  mass : 128 * a ≤ rhoStarConst .d3 * U
  surface : 2 * (314928 * collarFactor .d3 (M-1)) ≤ a * R
  layer : P * activeFactor .d3 M ≤ a/2 * width^2

lemma cubic_allowance {M q l : ℕ} {S : ℝ}
    (hC : 0 < C) (ha : 0 < a)
    (hU : 128*a ≤ rhoStarConst .d3 * U)
    (hf : 2 * (314928 * collarFactor .d3 (M-1)) ≤ a*R)
    (hs : 1 ≤ S) (hw : (q:ℝ)/R ∈ Set.Icc S (S+1))
    (hmesh : ((l:ℝ)/R) * ((q:ℝ)/R) ≤ 1)
    (hb : 4 * cubicWall C * activeFactor .d3 M ≤ a*S)
    (hd : 0 < δ) (hμ : |R^2 * μ| ≤ kappaConst .d3 + 1)
    (hv : 4 * Exterior.redVolume C * activeFactor .d3 M * δ * (S+1) ≤ a) :
    CubicAllowance M a R U (contourPrice C R μ δ q l) ((q:ℝ)/R) := by
  refine ⟨hs.trans hw.1,hU,hf,?_⟩
  let x := (q:ℝ)/R
  let A := activeFactor .d3 M
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one (hs.trans hw.1)
  have hA : 0 < A := by unfold A activeFactor collarFactor; positivity
  have hκ := Sec1.kappaConst_pos .d3
  have hk : 0 < Exterior.redVolume C := by unfold Exterior.redVolume; positivity
  have h₁ := hv.trans' (mul_le_mul_of_nonneg_left hw.2
    (show 0 ≤ 4 * Exterior.redVolume C * activeFactor .d3 M * δ by change 0 ≤ 4 * _ * A * δ; positivity))
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left hw.1 ha.le)
  have h₃ : C * (1 + 1800 + 1800^2 + 4^2 + 12 * ((l:ℝ)/R)*((q:ℝ)/R)) ≤ cubicWall C := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith only [hmesh]
  have h₄ : C * (1 + |R^2 * μ|) ≤ Exterior.redVolume C :=
    mul_le_mul_of_nonneg_left (by gcongr) hC.le
  unfold contourPrice
  refine (mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ hd.le) (pow_pos hx 3).le)
    (mul_le_mul_of_nonneg_right h₃ hx.le)) hA.le).trans ?_
  dsimp only [x,A] at *
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((q:ℝ)/R)),
    mul_le_mul_of_nonneg_right h₂ hx.le]

lemma cubic_boundary (hL : 3 ≤ L) (hM : 2 ≤ G.M) (hR : 0 < polaronR .d3 U)
    (hn : ‖ψ‖ = 1) (h : G.DualSurface s r B π)
    (hf : 2 * (314928 * collarFactor .d3 (G.M-1)) ≤ a * polaronR .d3 U) :
    π.mean (fun I => (boundary .d3 L (I ∪ B)).card / polaronR .d3 U ^ 3) ≤
      a/2 * G.scale U 0 ^ 2 * G.payment U s ψ := by
  rw [← π.mean_const (_ * G.payment U s ψ)]
  apply π.mean_le
  intro I hi
  have hp := G.payment_nn U s ψ
  have hc := G.collar_card_price U s (by omega : 1 ≤ G.M-1) hn
  have he := (G.dual_area hL h hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (sq_nonneg _))
  rw [G.scale_base,div_pow,div_le_iff₀ (by positivity)]
  refine he.trans ?_
  rw [show a/2 * ((G.q:ℝ)^2 / polaronR .d3 U ^ 2) * G.payment U s ψ * polaronR .d3 U ^ 3 =
    a * polaronR .d3 U * (G.payment U s ψ * (G.q:ℝ)^2)/2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hf (mul_nonneg hp (sq_nonneg (G.q:ℝ)))]

lemma cubic_cost {P : ℝ} (hu : 0 < U) (hR : 1 ≤ polaronR .d3 U)
    (ha : 0 < a) (hn : ‖ψ‖ = 1)
    (h : CubicAllowance G.M a (polaronR .d3 U) U P (G.scale U 0)) :
    P * G.contourCost s U ψ hn ≤
      a/2 * G.scale U 0 ^ 2 * G.payment U s ψ +
      nearDoublons (d := .d3) U (G.nearSites s) ψ / 128 := by
  let F := Pure (d := .d3) ψ hn
  have hρ := Sec1.rhoStarConst_pos .d3
  have hx := G.positive_scale hu 0
  have he : 1 ≤ activeFactor .d3 G.M := by
    unfold activeFactor collarFactor
    exact le_add_of_nonneg_left (by positivity)
  have hc : P ≤ a/2 * G.scale U 0 ^ 2 := by
    rcases le_total 0 P with hp|hp
    · exact (le_mul_of_one_le_right hp he).trans h.layer
    exact hp.trans (by positivity)
  have hs := mul_le_mul_of_nonneg_left h.scale ha.le
  have hr := le_mul_of_one_le_left hu.le (one_le_pow₀ hR (n := 2))
  have hh : P / (rhoStarConst .d3 * G.scale U 0 ^ Dim.d3.toNat) ≤
      polaronR .d3 U ^ 2 * U / 128 := by
    rw [div_le_iff₀ (by positivity)]
    have hl := h.mass.trans (mul_le_mul_of_nonneg_left hr hρ.le)
    norm_num [Dim.toNat]
    linarith only [hc,mul_le_mul_of_nonneg_right hs (sq_nonneg (G.scale U 0)),
      mul_le_mul_of_nonneg_right hl (pow_pos hx 3).le, mul_pos ha (pow_pos hx 3)]
  rw [contourCost,mul_add,← mul_assoc,pure_D U _ hn]
  refine add_le_add (mul_le_mul_of_nonneg_right h.layer (G.payment_nn U s ψ)) ?_
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hh (D_pos F _)

end ExactHubbard.Layout
