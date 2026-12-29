-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarWeight
public import ExactHubbard.PlanarNear
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable [NeZero p] [NeZero p₁] {W : Window}
open FixedU.Marginal
variable {C₀ C₁ Cw a ε η x : ℝ} {Z : Interaction .d2} {H : Contacts Z U b}
    {K : Cells .d2 L (polaronR .d2 U) w}

def planarWall (δ y : ℝ) := reductionCost δ y * weightFactor

lemma reductionCost_pos (hd : 0 < δ) (y : ℝ) : 0 < reductionCost δ y := by
  have := step1ExConst2D_pos
  have := Sec1.kappaConst_pos .d2
  unfold reductionCost
  positivity

structure PlanarAllowance (M : ℕ) (a R U δ y : ℝ) : Prop where
  scale : 1 ≤ y
  mass : 128 * a ≤ rhoStarConst .d2 * U
  surface : 2 * (1584 * collarFactor .d2 (M-1)) ≤ a * R
  layer : planarWall δ y * activeFactor .d2 M ≤ a/2 * y

lemma planar_cost (hu : 0 < U) (hR : 1 ≤ polaronR .d2 U)
    (ha : 0 < a) (hd : 0 < δ) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (h : PlanarAllowance G.M a (polaronR .d2 U) U δ (G.scale U 0))
    (hM : 1 ≤ G.M) (t : Draw .d2 G.q)
    (hP : (G.cleared s t hu (Pure (d := .d2) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph 2 L) g) :
    let F := projectedFamily (numbered P) g
    reductionCost δ ((G.q:ℝ)/polaronR .d2 U) * (∑ i, G.layerWeight s U (coord F i)) ≤
      a/2 * G.scale U 0 * G.payment U s ψ + nearDoublons (d := .d2) U (G.nearSites s) ψ / 128 := by
  intro F
  let φ := Pure (d := .d2) ψ hn
  let A := planarWall δ (G.scale U 0)
  have ha' : 0 < A := mul_pos (reductionCost_pos hd _) weightFactor_pos
  have hρ := Sec1.rhoStarConst_pos .d2
  have hx := G.positive_scale hu 0
  have he : 1 ≤ activeFactor .d2 G.M := by
    unfold activeFactor collarFactor
    exact le_add_of_nonneg_left (by positivity)
  have hc : A ≤ a/2 * G.scale U 0 := (le_mul_of_one_le_right ha'.le he).trans h.layer
  have hr := le_mul_of_one_le_left hu.le (one_le_pow₀ hR (n := 2))
  have hh : A / (rhoStarConst .d2 * G.scale U 0 ^ Dim.d2.toNat) ≤
      polaronR .d2 U ^ 2 * U / 128 := by
    rw [div_le_iff₀ (by positivity)]
    have hl := h.mass.trans (mul_le_mul_of_nonneg_left hr hρ.le)
    norm_num [Dim.toNat]
    have hs' := mul_le_mul_of_nonneg_left (le_self_pow₀ h.scale (by decide : 2 ≠ 0)) ha.le
    linarith only [hc,hs',mul_le_mul_of_nonneg_right hl (sq_nonneg (G.scale U 0)),mul_pos ha hx]
  have hw := G.active_weight hu hb hs ho hn t
    (Finset.Subset.refl (G.collar s (G.M-1))) (by omega) hP hg
  unfold layerWeight
  rw [← Finset.mul_sum,sum_weight,← G.scale_base,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw ha'.le).trans ?_
  rw [mul_add,← mul_assoc,pure_D U _ hn]
  refine add_le_add (mul_le_mul_of_nonneg_right h.layer (G.payment_nn U s ψ)) ?_
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hh (D_pos φ _)

omit [NeZero L] in
lemma planar_end (h : 8 ≤ x*(L:ℝ)) :
    8*(L:ℝ)/polaronR .d2 U^2 ≤ x * volume .d2 U L := by
  unfold volume torusSites
  rw [Nat.cast_pow,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  simpa only [Dim.toNat,pow_two,mul_assoc] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg L)

end ExactHubbard.Layout
