-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarTotal
public import ExactHubbard.PlanarEarnings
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
variable {L p l r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
  {n : ℕ} {F : Heat.Family (Fin n) .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}
    {J : PlanarReplacements T} {Z : Region .d2 L}
variable {cost : Sites .d2 L → Fin T.n → ℝ}
    {K : Cells .d2 L (polaronR .d2 U) w}
open Leaf

structure PlanarGainRates (U b C₂ C cp cT c₀ δ₁ δ₂ : ℝ) : Prop where
  label : 220 * labelPenalty b * δ₁ ≤ 1
  doubled : cT/4 * G.planeShareRate U b cp * labelPenalty b /
    (rhoStarConst .d2 * G.scale U 0 ^2) ≤ polaronR .d2 U ^ 2 * U / 128
  hot : cT/4 * G.planeShareRate U b cp * (planeHotFactor C C₂ / G.scale U 0 ^2) * 333000 ≤ 1/2
  trace : earningRate cT c₀ * δ₂ * collarFactor .d2 G.M ≤
    interface .d2 b (G.scale U 0) (gainConstant cT cp)

namespace PlanarSurfaceData
variable {G}
    (h : G.PlanarSurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

theorem combined (e : Sites .d2 L → ℝ) (he₀ : ∀ a, 0 ≤ e a)
    (hT : 0 < cT) (hrate : G.PlanarGainRates U b C₂ C cp cT c₀ δ₁ δ₂) :
    let R := polaronR .d2 U
    let z := G.planeProfile K W η C₂ F (β+e) T (G.lowSide s t)ᶜ
    7 * interface .d2 b (G.scale U 0) (gainConstant cT cp) * G.payment U s ψ +
      earningRate cT c₀ * (∑ a ∈ G.earns s r, z a) ≤
    cT/2 * (∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a)) +
      heatPayment .d2 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F +
      ((1/441:ℝ)/4) * (∑ a ∈ G.earning s r R C₂ F, e a) +
      nearDoublons (d := .d2) U (G.nearSites s) ψ / 128 := by
  intro R z
  let P := Pure (d := .d2) ψ h.normalized
  let D := P.avg (localDoublons (G.nearSites s))
  let N := rhoStarConst .d2 * G.scale U 0 ^2
  have he : 0 ≤ heatPayment .d2 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Heat.fiveEnergy_nonneg ..)
  have hm : 0 ≤ ∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a) :=
    Finset.sum_nonneg fun a ha => T.ν.mean_nonneg (h.cold.nonnegative a ha)
  have hd : 0 ≤ D := D_pos P _
  have hpay := G.payment_nn U s ψ
  have hy : earningRate cT c₀ * (2/c₀) ≤ cT/4 :=
    (mul_le_mul_of_nonneg_right (min_le_left (cT*c₀/8) (1/1332000)) (div_nonneg (by norm_num) h.cell.le)).trans_eq
      (by have := h.cell; field_simp; ring)
  rw [pure_D U _ h.normalized,show polaronR .d2 U ^ 2 * U *
    (Pure (d := .d2) ψ h.normalized).avg (localDoublons (G.nearSites s)) / 128 =
    polaronR .d2 U ^ 2 * U / 128 * D by unfold D P; ring]
  have h₁'' :
      G.planeShareRate U b cp / 110 * G.payment U s ψ ≤
        (∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a)) +
        G.planeShareRate U b cp * (labelPenalty b/N) * D +
        G.planeShareRate U b cp * (planeHotFactor C C₂ / G.scale U 0 ^2) * 333000 *
          heatPayment .d2 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F := by
    refine (total_arithmetic hpay h.rate hrate.label h.total_cover).trans_eq ?_
    unfold N D P R
    ring
  let M := ∑ a ∈ G.earning s r R C₂ F, e a
  have hM : 0 ≤ M := Finset.sum_nonneg fun a _ => he₀ a
  have hde : earningRate cT c₀ ≤ (1/441:ℝ)/4 :=
    (min_le_right _ (1/1332000:ℝ)).trans (by norm_num)
  have h₃ : cT/4 * G.planeShareRate U b cp * (labelPenalty b/N) ≤ polaronR .d2 U^2 * U/128 := by
    rw [← mul_div_assoc]
    exact hrate.doubled
  have h₅ : earningRate cT c₀ * (δ₂ * collarFactor .d2 G.M) ≤
      interface .d2 b (G.scale U 0) (gainConstant cT cp) := by
    rw [← mul_assoc]
    exact hrate.trace
  have h₂ := sub_le_iff_le_add.mpr (h.earns_total e he₀)
  have hc := combine_gain hpay hm he hd hT (earning_pos hT h.cell).le (G.planar_gain_identity U b cT cp)
    h₁'' h₂ h₃ hrate.hot h₅ hy (min_le_right _ _)
  dsimp only [M,R,z] at hM ⊢
  linarith only [hc,mul_le_mul_of_nonneg_right hde hM]

end PlanarSurfaceData

end ExactHubbard.Layout
