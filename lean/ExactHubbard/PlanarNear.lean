-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SnappedUnion
public import ExactHubbard.PlanarTest
public import ExactHubbard.PlanarConditions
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

lemma planar_near (hZ : Z.BoundsAt U C₀ ε L) (hu : 0 < U)
    (hU : 128 * (272*(Dim.d2.toNat:ℝ)) ≤ U) (hq : 2 ≤ G.q)
    (hx : 0 ≤ x)
    (hc : Comparison H ε C₁ Cw C₂ τ η x hq p p₁ l l₁ W K)
    (hs : ¬ G.Solid s) (hn : ‖ψ‖ = 1) (hr : 10 ≤ r) (hM : r+3 ≤ G.M)
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (t : Draw .d2 G.q) {κ : V .d2 L → ℝ} (hk : ∀ y, κ y ∈ Set.Icc (0:ℝ) (U/4))
    (hp : CellParams L p l) (hlq : 8*l ≤ G.q)
    (hP : (G.cleared s t hu (Pure (d := .d2) ψ hn)).RecordedBy P) :
    let f := G.cleared s t hu (Pure (d := .d2) ψ hn)
    let O := G.dense s r
    let π := Exterior.law hq p l O
    0 ≤ π.mean (net H ε f κ) +
      PlanarCost.interfaceCost p p₁ l l₁ G.q W K C₁ Cw C₂ b τ η O (projectedFamily (numbered P) g) +
      nearDoublons (d := .d2) U (G.nearSites s) ψ / 128 + x * volume .d2 U L := by
  intro f O π
  refine G.dense_net (s := s) (H := H) (r := r)
    (T := PlanarCost.interfaceCost p p₁ l l₁ G.q W K C₁ Cw C₂ b τ η O (projectedFamily (numbered P) g))
    hZ hq hu hU hn hr hM t κ π (fun _ h => G.near_snapped hp hlq h) hx ?_ ?_
  · intro _ ho
    exact hc (u := canonical (d := .d2)) hg (fun _ => permute_valid _) κ hk
      (G.core s .full r) (Finset.filter_subset _ _) ho (G.dense_proper hs r) hP
  intro hz
  have he : O = ∅ := hz
  have hs' : surfaceCubes .d2 G.q O = ∅ := by simp [he,surfaceCubes,WeakExchange.thicken,rim,boundary]
  simp [PlanarCost.interfaceCost,hs']

lemma planar_boundary {π : Law (Region .d2 L)}
    (hL : 3 ≤ L) (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (t : Draw .d2 G.q)
    (hw : 0 < w) (hR : 0 < polaronR .d2 U)
    (hn : ‖ψ‖ = 1) (h : SurfaceLaw .d2 (polaronR .d2 U) w 10 G.q (G.dense s r) π)
    (hf : 2 * (1584 * collarFactor .d2 (G.M-1)) ≤ a * polaronR .d2 U) :
    π.mean (fun I => (boundary .d2 L (I ∪ G.lowSide s t)).card / polaronR .d2 U ^ 2) ≤
      a/2 * G.scale U 0 * G.payment U s ψ := by
  rw [← π.mean_const (_ * G.payment U s ψ)]
  apply π.mean_le
  intro I hi
  have hl (z : V .d2 L) (hz : z ∈ corners .d2 L G.q)
      (hx : (cube G.q z ∩ rim .d2 (I ∪ G.lowSide s t)).Nonempty) :
      z ∈ G.collar s (G.M-1) := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
    have hs := G.collar_mono s (by omega : r+3 ≤ G.M-1)
      (G.two_rims hr t hw hR h hi x (Finset.mem_union_left _ hx'))
    have he := Whitney.eq_cornerOf_of_mem_cube G.grid.divides
      (Outside.siteCorner_mem_corners G.grid.positive x) (Outside.mem_cube_siteCorner G.grid.positive x)
    rwa [he,← Whitney.eq_cornerOf_of_mem_cube G.grid.divides hz hx] at hs
  have hb := GluePrice.card_boundary_le_surfaceCubes G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) hL (G.two_planes t h hi) hl
  norm_num [Dim.toNat] at hb
  have hp := G.payment_nn U s ψ
  have hc := G.collar_card_price U s (by omega : 1 ≤ G.M-1) hn
  have he := hb.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (Nat.cast_nonneg _))
  rw [G.scale_base,div_le_iff₀ (by positivity)]
  refine he.trans ?_
  rw [show a/2 * ((G.q:ℝ) / polaronR .d2 U) * G.payment U s ψ * polaronR .d2 U ^ 2 =
    a * polaronR .d2 U * (G.payment U s ψ * (G.q:ℝ))/2 by field_simp]
  linarith only [mul_le_mul_of_nonneg_right hf (mul_nonneg hp (Nat.cast_nonneg G.q))]

end ExactHubbard.Layout
