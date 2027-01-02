-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DenseEdge
public import ExactHubbard.CubicComparison
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore Absorb Coherent CellSurface FixedU.Marginal
variable {L m n r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
    {C C₀ b w ς ζ τ η C₂ U ε x : ℝ} {Z : Interaction .d3} {H : Contacts Z U b}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ}

lemma cubic_near (hZ : Z.BoundsAt U C₀ ε L) (hu : 0 < U)
    (hU : 128 * (272*(Dim.d3.toNat:ℝ)) ≤ U) (hq : 2 ≤ G.q)
    (hτ : 0 < τ) (hx : 0 ≤ x)
    (hc : PhysicalComparison H C C₀ C₂ ε w ς ζ η x hτ hq L)
    (hs : ¬ G.Solid s) (hn : ‖ψ‖ = 1) (hr : 10 ≤ r) (hM : r+3 ≤ G.M)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (t : Draw .d3 G.q) {κ : V .d3 L → ℝ} (hk : ∀ y, κ y ∈ Set.Icc (0:ℝ) (U/4))
    (hp : CellParams L m (Exterior.side (polaronR .d3 U)))
    (hlq : 8*Exterior.side (polaronR .d3 U) ≤ G.q)
    (K : Cells .d3 L (polaronR .d3 U) w) (hd : K.k ∣ G.q) (hoff : K.offset = 0)
    {P : Recorded .d3 L n}
    (hP : (G.cleared s t hu (Pure (d := .d3) ψ hn)).RecordedBy P) :
    let f := G.cleared s t hu (Pure (d := .d3) ψ hn)
    let O := G.dense s r
    let R := polaronR .d3 U
    let π := Exterior.law hq m (Exterior.side R) O
    let hv := CellSurface.validCellParams_iff_cellParams.mpr hp
    0 ≤ π.mean (net H ε f κ) +
      interfaceCost C C₀ C₂ b w ς ζ η R G.q O K hv hτ (amplitudes g (numbered P).ψ) +
      nearDoublons (d := .d3) U (G.nearSites s) ψ / 128 + x * volume .d3 U L := by
  intro f O R π hv
  refine G.dense_net (s := s) (H := H) (r := r)
    (T := interfaceCost C C₀ C₂ b w ς ζ η R G.q O K hv hτ (amplitudes g (numbered P).ψ))
    hZ hq hu hU hn hr hM t κ π (fun _ h => G.near_snapped hp hlq h) hx ?_ ?_
  · intro _ ho
    exact hc (u := canonical (d := .d3)) hg (fun _ => permute_valid _) κ hk hp K G.grid hd hoff
      (G.core s .full r) (Finset.filter_subset _ _) ho (G.dense_proper hs r) hP
  intro hz
  have he : O = ∅ := hz
  have hs' : surfaceCubes .d3 G.q O = ∅ := by simp [he,surfaceCubes,WeakExchange.thicken,rim,boundary]
  simp [interfaceCost,GlueAverage.firstPrice,GlueAverage.area,hs']

end ExactHubbard.Layout
