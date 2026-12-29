-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SurfaceShares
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

lemma contour_card (s : G.Record) (U : ℝ) (hn : ‖ψ‖ = 1) :
    ((G.contour s).card:ℝ) ≤ 2*G.payment U s ψ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun X _ =>
    mul_le_mul_of_nonneg_left (G.contour_size U s X) (sq_nonneg ‖ψ X‖)
  rw [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul] at h
  unfold payment
  simp only [mul_left_comm (‖ψ _‖ ^ 2) 2,← Finset.mul_sum] at h
  exact h

namespace SurfaceData
variable {G}
    (h : G.SurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

lemma total_cover :
    let R := polaronR .d3 U
    let v := G.scale U 0 ^ 3
    let D := (Pure (d := .d3) ψ h.normalized).avg (localDoublons (G.nearSites s))
    let E := heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F
    G.payment U s ψ ≤ 55 *
      ((∑ a ∈ corners .d3 L G.q, T.ν.mean (cost a)) / G.shareRate U b cp +
        labelPenalty b * (2*G.payment U s ψ * δ₁ + D/(rhoStarConst .d3*v)) +
        hotFactor C C₂ / v * (333000*E)) := by
  intro R v D E
  have hsub : G.contour s ⊆ corners .d3 L G.q := fun _ ha => G.contour_center ha
  have hr := polaronR_pos .d3 h.positive
  have hs := G.positive_scale h.positive 0
  have hM : 0+1 ≤ G.M := by have := h.fits; omega
  have hd := G.double_fraction_budget h.positive h.normalized
    (fun a ha => G.contour_inside ha 0 : G.contour s ⊆ G.collar s 0) hM
  have he := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      G.allocation_nn s r hr C₂ F a).trans (G.allocation_sum s r hr h.threshold h.measured)
  have hh := h.covered
  have hi : incidenceFactor .d3 = 55 := by norm_num [incidenceFactor,Dim.toNat]
  rw [hi] at hh
  simp only [allowance,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num))
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
      T.ν.mean_nonneg (h.cold.nonnegative a ha)) h.rate.le
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (G.contour_card s U h.normalized) h.error₁) hd)
      (label_penalty_pos h.density.1).le
  exact mul_le_mul_of_nonneg_left he (div_nonneg
    (zero_le_one.trans (hot_factor_one h.cap (zero_le_one.trans h.threshold))) (pow_pos hs 3).le)

end SurfaceData

lemma total_arithmetic {P S E D H L u δ : ℝ} (hp : 0 ≤ P) (hu : 0 < u) (hl : 220*L*δ ≤ 1)
    (h : P ≤ 55 * (S/u + L * (2*P*δ + D) + H * (333000*E))) :
    u/110 * P ≤ S + u*L*D + u*H*333000*E := by
  have hh := mul_le_mul_of_nonneg_left h hu.le
  have he : u*(S/u) = S := mul_div_cancel₀ _ hu.ne'
  linarith only [hh,he,mul_le_mul_of_nonneg_right hl (mul_nonneg hu.le hp)]

def gainConstant (cT cp : ℝ) := cT * cp / 3520

def earningRate (cT c₀ : ℝ) := min (cT*c₀/8) (1/1332000)

lemma earning_pos (hT : 0 < cT) (hc : 0 < c₀) : 0 < earningRate cT c₀ :=
  lt_min (by positivity) (by norm_num)

lemma gain_identity (U b cT cp : ℝ) :
    cT/4 * (G.shareRate U b cp/110) =
      8 * interface .d3 b (G.scale U 0) (gainConstant cT cp) := by
  unfold interface gainConstant shareRate unitPrice
  rw [G.scale_base]
  norm_num only [Dim.toNat]
  ring

end ExactHubbard.Layout
