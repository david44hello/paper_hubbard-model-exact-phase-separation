-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarShares
public import ExactHubbard.ShareTotal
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
open Leaf

lemma planar_contour_card (s : G.Record) (U : ℝ) (hn : ‖ψ‖ = 1) :
    ((G.contour s).card:ℝ) ≤ 2*G.payment U s ψ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun X _ =>
    mul_le_mul_of_nonneg_left (G.contour_size U s X) (sq_nonneg ‖ψ X‖)
  rw [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul] at h
  unfold payment
  simp only [mul_left_comm (‖ψ _‖ ^ 2) 2,← Finset.mul_sum] at h
  exact h

namespace PlanarSurfaceData
variable {G}
    (h : G.PlanarSurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

lemma total_cover :
    let R := polaronR .d2 U
    let v := G.scale U 0 ^2
    let D := (Pure (d := .d2) ψ h.normalized).avg (localDoublons (G.nearSites s))
    let E := heatPayment .d2 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F
    G.payment U s ψ ≤ 55 *
      ((∑ a ∈ corners .d2 L G.q, T.ν.mean (cost a)) / G.planeShareRate U b cp +
        labelPenalty b * (2*G.payment U s ψ * δ₁ + D/(rhoStarConst .d2*v)) +
        planeHotFactor C C₂ / v * (333000*E)) := by
  intro R v D E
  have hsub : G.contour s ⊆ corners .d2 L G.q := fun _ ha => G.planar_contour_center ha
  have hr := polaronR_pos .d2 h.positive
  have hs := G.positive_scale h.positive 0
  have hM : 0+1 ≤ G.M := by have := h.fits; omega
  have hd := G.double_fraction_budget h.positive h.normalized
    (fun a ha => G.planar_contour_inside ha 0 : G.contour s ⊆ G.collar s 0) hM
  have he := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ =>
      G.planar_allocation_nn s r hr C₂ F a).trans (G.planar_allocation_sum s r hr h.threshold h.measured)
  have hh := h.covered
  have hi : incidenceFactor .d2 ≤ 55 := by norm_num [incidenceFactor,Dim.toNat]
  have hpos := Finset.sum_nonneg (s := G.contour s) (fun _ ha => h.allowance_nn ha)
  replace hh := hh.trans (mul_le_mul_of_nonneg_right hi hpos)
  simp only [planeAllowance,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by norm_num))
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ =>
      T.ν.mean_nonneg (h.cold.nonnegative a ha)) h.rate.le
  · exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (G.planar_contour_card s U h.normalized) h.error₁) hd)
      (label_penalty_pos h.density.1).le
  exact mul_le_mul_of_nonneg_left he (div_nonneg
    (zero_le_one.trans (planar_hot_factor_one h.cap (zero_le_one.trans h.threshold))) (pow_pos hs 2).le)

end PlanarSurfaceData

lemma planar_gain_identity (U b cT cp : ℝ) :
    cT/4 * (G.planeShareRate U b cp/110) =
      8 * interface .d2 b (G.scale U 0) (gainConstant cT cp) := by
  unfold interface gainConstant planeShareRate planeUnitPrice
  rw [G.scale_base]
  norm_num only [Dim.toNat]
  ring

end ExactHubbard.Layout
