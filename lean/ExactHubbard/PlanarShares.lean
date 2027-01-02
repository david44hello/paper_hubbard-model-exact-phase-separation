-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarData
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
namespace PlanarSurfaceData
variable {G}
    (h : G.PlanarSurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

omit h in
lemma mean_divide (T : SpinTable .d2 L) (f : Fin T.n → ℝ) (x : ℝ) :
    T.ν.mean (fun i => f i/x) = T.ν.mean f / x := by
  simp only [Law.mean,Finset.sum_div,mul_div_assoc]

lemma charge_near (ha : a ∈ G.contour s) : G.closeToEdge s .full (r-9) a :=
  withinDist_mono (by have := h.radius; omega : 1 ≤ r-9) (G.planar_charged_close ha)

lemma hot_allowance (ha : a ∈ G.contour s)
    (hh : a ∈ G.planeHalo s r (polaronR .d2 U) C₂ F) :
    G.signedSize U a ψ ≤ G.planeAllowance s r U b C₂ C cp δ₁ ψ F T cost a := by
  have hp := G.planar_hot_price h.positive h.cap h.threshold h.radius h.fits h.measured ha hh
    h.positions (h.charge a ha).some (h.occupation a (G.planar_contour_center ha))
  have hb := h.density.1
  have hk : 1 ≤ labelPenalty b := le_add_of_nonneg_right (by positivity)
  have hd := le_mul_of_one_le_left (add_nonneg h.error₁ (G.double_nn h.positive a ψ)) hk
  unfold planeAllowance
  linarith only [hp,hd,h.error₁,(h.costs ha).1]

lemma mixed_allowance (ha : a ∈ G.contour s) (hk : G.kind s a = .low) :
    G.signedSize U a ψ ≤ G.planeAllowance s r U b C₂ C cp δ₁ ψ F T cost a := by
  let R := polaronR .d2 U
  let Y := (G.lowSide s t)ᶜ
  by_cases hh : a ∈ G.planeHalo s r R C₂ F
  · exact h.hot_allowance ha hh
  have hr := polaronR_pos .d2 h.positive
  have hc := G.planar_contour_center ha
  have hl := h.cold_loss hc (h.charge_near ha) (G.contour_close ha) hh
  have he := G.mixed_price h.positive h.density h.leaf h.on h.normalized (G.planar_contour_inside ha _) hk
    (h.charge a ha).some
    (T := fun i => cost a i / G.planeShareRate U b cp)
    (fun i _ => div_nonneg (h.cold.nonnegative a hc i) h.rate.le)
    (fun i _ => ((T.row i).count_loss G.grid hr h.width hc Y).1) hl.1
    (fun i hi htest => (le_div_iff₀ h.rate).mpr (by
      rw [mul_comm]
      exact (h.cold.paid a hc (h.charge_near ha) hh i hi).1 htest))
  rw [mean_divide] at he
  exact he.trans (le_add_of_nonneg_right (h.costs ha).2.2)

lemma pair_allowance (ha : a ∈ G.contour s) (hz : z ∈ G.contour s)
    (hk : G.kind s a = .full) (hz' : G.kind s z = .void) (hd : torusMaxDist a z ≤ G.q) :
    1 ≤ G.planeAllowance s r U b C₂ C cp δ₁ ψ F T cost a + G.planeAllowance s r U b C₂ C cp δ₁ ψ F T cost z := by
  let R := polaronR .d2 U
  let Y := (G.lowSide s t)ᶜ
  by_cases hh : a ∈ G.planeHalo s r R C₂ F
  · refine le_trans (b := G.signedSize U a ψ) ?_ ((h.hot_allowance ha hh).trans
      (le_add_of_nonneg_right (h.allowance_nn hz)))
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have hr := polaronR_pos .d2 h.positive
  have hc := G.planar_contour_center ha
  have hzc := G.planar_contour_center hz
  have hl := h.cold_loss hc (h.charge_near ha) (G.contour_close ha) hh
  have he := G.neighbor_price h.positive h.density h.leaf h.on (G.planar_contour_inside ha _) hk
    (G.planar_contour_inside hz _) hz' (h.charge a ha).some (h.charge z hz).some
    (T := fun i => (cost a i + cost z i) / G.planeShareRate U b cp)
    (fun i _ => div_nonneg (add_nonneg (h.cold.nonnegative a hc i) (h.cold.nonnegative z hzc i))
      h.rate.le)
    (fun i _ => ((T.row i).count_loss G.grid hr h.width hc Y).1)
    (fun i _ => ((T.row i).count_loss G.grid hr h.width hzc Y).1) hl.1
    (fun i hi h₁ h₂ => (le_div_iff₀ h.rate).mpr (by
      rw [one_mul]
      exact (h.cold.paid a hc (h.charge_near ha) hh i hi).2.1 z hzc hd h₁ h₂))
  rw [mean_divide,Law.mean_add,add_div] at he
  unfold planeAllowance
  linarith only [he,(h.costs ha).2.1,(h.costs ha).2.2,(h.costs hz).2.2]

lemma covered :
    G.payment U s ψ ≤ incidenceFactor .d2 *
      ∑ a ∈ G.contour s, G.planeAllowance s r U b C₂ C cp δ₁ ψ F T cost a :=
  G.payment_cover s h.normalized (fun _ ha => h.allowance_nn ha)
    (fun _ ha => h.mixed_allowance ha) (fun _ ha _ hz => h.pair_allowance ha hz)

end PlanarSurfaceData

end ExactHubbard.Layout
