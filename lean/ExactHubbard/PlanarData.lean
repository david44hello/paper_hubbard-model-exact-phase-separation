-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarCold
public import ExactHubbard.PlanarHotMeasure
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

structure PlanarSurfaceData (G : Layout .d2 L) (s : G.Record) (r : ℕ) (U b c₅ C₂ C : ℝ)
    (ψ : Vec .d2 L) (F : Heat.Family ι .d2 L) (t : Draw .d2 G.q)
    {w : ℝ} (K : Cells .d2 L (polaronR .d2 U) w) (W : Window)
    (η cp c₀ δ₁ δ₂ : ℝ) (T : SpinTable .d2 L) (β : Sites .d2 L → ℝ)
    (cost : Sites .d2 L → Fin T.n → ℝ) : Prop where
  positive : 0 < U
  density : b ∈ Set.Ioc (0:ℝ) (1/8)
  width : 0 < w
  cp_pos : 0 < cp
  cell : 0 < c₀
  error₁ : 0 ≤ δ₁
  error₂ : 0 ≤ δ₂
  threshold : 1 ≤ C₂
  cap : 0 ≤ C
  radius : 10 ≤ r
  fits : r+10 ≤ G.M
  leaf : s ∈ G.leaves
  on : G.onLeaf U b c₅ s ψ
  normalized : ‖ψ‖ = 1
  measured : nsq F = 1
  beta : ∀ a, 0 ≤ β a
  positions : ∀ u, T.avg (fun e => e.post.mean u) = ∑ i, ∑ a, u (holes a) * ‖coord F i a‖^2
  charge : ∀ a ∈ G.contour s, Nonempty (G.ConditionedCount U a ψ T.ν
    (fun i => cubeOcc (T.row i).raw G.grid (polaronR .d2 U) a))
  occupation : ∀ a ∈ corners .d2 L G.q, WeakExchange.occupation .d2 (enlarged .d2 L G.q a) F ≤
    Heat.fiveEnergy .d2 (polaronR .d2 U) G.q F a + C * G.scale U 0^2
  trace : G.PlanarTraceBounds s t T K F (C₂+1) η δ₁ δ₂ β
  cold : G.PlanarColdPrices F s r K W η C₂ b cp c₀ T (G.lowSide s t)ᶜ cost

def planeShareRate (U b cp : ℝ) := G.planeUnitPrice (polaronR .d2 U) b cp

def planeAllowance (s : G.Record) (r : ℕ) (U b C₂ C cp δ₁ : ℝ) (ψ : Vec .d2 L)
    (F : Heat.Family ι .d2 L) (T : SpinTable .d2 L) (cost : Sites .d2 L → Fin T.n → ℝ)
    (a : Sites .d2 L) :=
  T.ν.mean (cost a) / G.planeShareRate U b cp +
  labelPenalty b * (δ₁ + G.doubleFraction U a ψ) +
  planeHotFactor C C₂ / G.scale U 0 ^2 * G.planeAllocation s r (polaronR .d2 U) C₂ F a

lemma planar_contour_center (ha : a ∈ G.contour s) : a ∈ corners .d2 L G.q :=
  by rw [← G.centers_zero]; exact (Finset.mem_filter.mp ha).1

lemma planar_contour_inside (ha : a ∈ G.contour s) (k : ℕ) : a ∈ G.collar s k :=
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1,a,ha,by rw [Whitney.torusMaxDist_self]; omega⟩

namespace PlanarSurfaceData
variable {G}
    (h : G.PlanarSurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β cost)
include h

lemma rate : 0 < G.planeShareRate U b cp :=
  G.planar_unit_price_pos (polaronR_pos .d2 h.positive) h.density.1 h.cp_pos

lemma cold_loss (ha : a ∈ corners .d2 L G.q) (hf : G.closeToEdge s .full (r-9) a)
    (hv : G.closeToEdge s .void 1 a) (hn : a ∉ G.planeHalo s r (polaronR .d2 U) C₂ F) :
    let Y := (G.lowSide s t)ᶜ
    let R := polaronR .d2 U
    T.avg (fun e => cubeOcc e.raw G.grid R a - cubeOcc (e.cut Y) G.grid R a) ≤ δ₁ ∧
    β a ≤ T.avg (fun e => K.badCharge η (e.cut Y) (enlarged .d2 L G.q a)) + δ₂ := by
  have he := G.planar_low_energy h.fits h.measured ha
    (withinDist_mono (by omega : r-9 ≤ r-8) hf) (G.planar_outside_lit hn)
  exact h.trace a ha hv (he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_pos (div_pos (Nat.cast_pos.mpr G.grid.positive) (polaronR_pos .d2 h.positive)) 2).le))

lemma costs (ha : a ∈ G.contour s) :
    0 ≤ T.ν.mean (cost a) / G.planeShareRate U b cp ∧
    0 ≤ labelPenalty b * (δ₁ + G.doubleFraction U a ψ) ∧
    0 ≤ planeHotFactor C C₂ / G.scale U 0 ^2 * G.planeAllocation s r (polaronR .d2 U) C₂ F a := by
  have hh := zero_le_one.trans (planar_hot_factor_one h.cap (zero_le_one.trans h.threshold))
  exact ⟨div_nonneg (T.ν.mean_nonneg (h.cold.nonnegative a (G.planar_contour_center ha))) h.rate.le,
    mul_nonneg (label_penalty_pos h.density.1).le (add_nonneg h.error₁ (G.double_nn h.positive _ _)),
    mul_nonneg (div_nonneg hh (pow_pos (G.positive_scale h.positive _) 2).le)
      (G.planar_allocation_nn s r (polaronR_pos .d2 h.positive) C₂ F a)⟩

lemma allowance_nn (ha : a ∈ G.contour s) :
    0 ≤ G.planeAllowance s r U b C₂ C cp δ₁ ψ F T cost a := by
  obtain ⟨ha,hb,hc⟩ := h.costs ha
  exact add_nonneg (add_nonneg ha hb) hc

end PlanarSurfaceData

end ExactHubbard.Layout
