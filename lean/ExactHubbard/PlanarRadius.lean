-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarPhysical
public import ExactHubbard.PlanarInterface
public import ExactHubbard.PlanarSmall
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

def PlanarMesh (W : Window) (C₁ Cw C₂ U b c c₅ η μ δ τ x k γ : ℝ) (hu : 0 < U)
    (hq : 2 ≤ G.q) (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (D : Cells .d2 L (polaronR .d2 U) w) : Prop :=
  ∀ s ∈ G.leaves, ¬ G.Solid s →
  ∀ ψ : Vec .d2 L, G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d2 G.q,
  ∀ {n : ℕ} {P : Recorded .d2 L n} {g : TJConf (V .d2 L) → ℝ},
  (G.cleared s t hu (Pure (d := .d2) ψ hn)).RecordedBy P →
  IsLocalGauge (torusGraph 2 L) g →
  ∃ z : V .d2 L → ℝ, (∀ a, 0 ≤ z a) ∧ (∀ a ∈ G.eligible s, z a ≤ 2 * G.scale U 0 ^ 2) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
    let R := polaronR .d2 U
    let O := G.dense s r
    let π := Exterior.law hq p l O
    let B := G.lowSide s t
    let F := projectedFamily (numbered P) g
    7 * interface .d2 b (G.scale U 0) c * G.payment U s ψ +
      γ * (∑ a ∈ G.earns s r, z a) +
      PlanarCost.interfaceCost p p₁ l l₁ G.q W D C₁ Cw C₂ b τ η O F ≤
    G.planarBill s r p p₁ l l₁ W R μ δ τ C₂ π B F +
      G.chargePrice s r U (priceTarget .d2 b c) k z +
      nearDoublons (d := .d2) U (G.nearSites s) ψ / 128 + x * volume .d2 U L

theorem planar_radius {c k γ : ℝ} (hu : 0 < U) (hq : 2 ≤ G.q)
    (hc : LayerConditions L p p₁ l l₁ G.q W (polaronR .d2 U) w H.m μ δ τ)
    (hbound : G.PlanarBound H W C₁ Cw C₂ (interface .d2 b 1 c) ε η μ δ τ (2*x) hu hq p p₁ l l₁ K)
    (hgain : G.PlanarMesh W C₁ Cw C₂ U b c c₅ η μ δ τ x k γ hu hq p p₁ l l₁ K) :
    G.AtRadius H ε c c₅ (3*x) (priceTarget .d2 b c) k γ hu := by
  intro s hs hns κ hκ ψ ho hn t B f
  obtain ⟨n,P,hP⟩ := recorded_exists f
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph 2 L) (torus_bipartite 2 L hc.even.2)
  obtain ⟨z,hz,hcap,hg'⟩ := hgain s hs hns ψ ho hn t hP hg
  refine ⟨z,hz,hcap,?_⟩
  intro r hr hrM
  let π := Exterior.law hq p l (G.dense s r)
  refine ⟨π,fun I hi => G.near_snapped hc.small hc.geometry.fine_small hi,n,P,hP,?_⟩
  have h := hbound hr hrM hs hns ho hn t hP hg κ hκ
  have he : interface .d2 b 1 c * G.scale U 0 = interface .d2 b (G.scale U 0) c := by
    simp [interface,Dim.toNat]
  dsimp only at h
  rw [he] at h
  exact mesh_arithmetic h (hg' r hr hrM)

end ExactHubbard.Layout
