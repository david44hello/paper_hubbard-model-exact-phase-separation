-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShareTotal
public import ExactHubbard.Earnings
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
open Leaf

structure GainRates (U b C₂ C cp cT c₀ δ₁ δ₂ : ℝ) : Prop where
  label : 220 * labelPenalty b * δ₁ ≤ 1
  doubled : cT/4 * G.shareRate U b cp * labelPenalty b /
    (rhoStarConst .d3 * G.scale U 0 ^ 3) ≤ polaronR .d3 U ^ 2 * U / 128
  hot : cT/4 * G.shareRate U b cp * (hotFactor C C₂ / G.scale U 0 ^ 3) * 333000 ≤ 1/2
  trace : earningRate cT c₀ * δ₂ * collarFactor .d3 G.M ≤
    interface .d3 b (G.scale U 0) (gainConstant cT cp)

lemma combine_gain {p m e i z u l k γ a d h y : ℝ}
    (hp : 0 ≤ p) (hm : 0 ≤ m) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hcT : 0 < cT) (hγ : 0 ≤ γ)
    (hu : cT/4 * (u/110) = 8*i)
    (h₁ : u/110 * p ≤ m + u*l*d + u*k*333000*e)
    (h₂ : z ≤ a*m + 666000*e + h*p)
    (h₃ : cT/4*u*l ≤ y) (h₄ : cT/4*u*k*333000 ≤ 1/2)
    (h₅ : γ*h ≤ i) (h₆ : γ*a ≤ cT/4) (h₇ : γ ≤ 1/1332000) :
    7*i*p + γ*z ≤ cT/2*m + e + y*d := by
  have h₈ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ cT/4 by positivity)
  rw [← mul_assoc,hu] at h₈
  linarith only [h₈,mul_le_mul_of_nonneg_left h₂ hγ,mul_le_mul_of_nonneg_right h₃ hd,
    mul_le_mul_of_nonneg_right h₄ he,mul_le_mul_of_nonneg_right h₅ hp,
    mul_le_mul_of_nonneg_right h₆ hm,mul_le_mul_of_nonneg_right h₇ he]

namespace SurfaceData
variable {G}
    (h : G.SurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

theorem combined (hT : 0 < cT) (hrate : G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂) :
    let R := polaronR .d3 U
    let z := G.profile K W η C₂ F β T (G.lowSide s t)ᶜ
    7 * interface .d3 b (G.scale U 0) (gainConstant cT cp) * G.payment U s ψ +
      earningRate cT c₀ * (∑ a ∈ G.earns s r, z a) ≤
    cT/2 * (∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a)) +
      heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F +
      nearDoublons (d := .d3) U (G.nearSites s) ψ / 128 := by
  intro R z
  let P := Pure (d := .d3) ψ h.normalized
  let D := P.avg (localDoublons (G.nearSites s))
  let N := rhoStarConst .d3 * G.scale U 0 ^ 3
  have he : 0 ≤ heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Heat.fiveEnergy_nonneg ..)
  have hm : 0 ≤ ∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a) :=
    Finset.sum_nonneg fun a ha => T.ν.mean_nonneg (h.cold.nonnegative a ha)
  have hd : 0 ≤ D := D_pos P _
  have hpay := G.payment_nn U s ψ
  have hy : earningRate cT c₀ * (2/c₀) ≤ cT/4 :=
    (mul_le_mul_of_nonneg_right (min_le_left (cT*c₀/8) (1/1332000)) (div_nonneg (by norm_num) h.cell.le)).trans_eq
      (by have := h.cell; field_simp; ring)
  rw [pure_D U _ h.normalized,show polaronR .d3 U ^ 2 * U *
    (Pure (d := .d3) ψ h.normalized).avg (localDoublons (G.nearSites s)) / 128 =
    polaronR .d3 U ^ 2 * U / 128 * D by unfold D P; ring]
  have h₁'' :
      G.shareRate U b cp / 110 * G.payment U s ψ ≤
        (∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a)) +
        G.shareRate U b cp * (labelPenalty b/N) * D +
        G.shareRate U b cp * (hotFactor C C₂ / G.scale U 0 ^ 3) * 333000 *
          heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F := by
    refine (total_arithmetic hpay h.rate hrate.label h.total_cover).trans_eq ?_
    unfold N D P R
    ring
  refine combine_gain hpay hm he hd hT (earning_pos hT h.cell).le (G.gain_identity U b cT cp)
    h₁'' h.earns_total ?_ hrate.hot ?_ hy (min_le_right _ _)
  · rw [← mul_div_assoc]
    exact hrate.doubled
  · rw [← mul_assoc]
    exact hrate.trace

end SurfaceData

end ExactHubbard.Layout
