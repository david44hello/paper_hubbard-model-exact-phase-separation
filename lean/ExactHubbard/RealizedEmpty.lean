-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SpinRealization
public import ExactHubbard.PhysicalLabels
public import ExactHubbard.RawEmpty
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
open HubbardCoexistence.Phys.Plaquette
open Exterior (smallCosts smallKinetic)
open WeakExchange.Outside (weightedKinetic weightedOccupation)
variable {L n p r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
    {C C₀ b w ς ζ τ η C₂ U ε x : ℝ} {Z : Interaction .d3} {H : Contacts Z U b}
    {ψ : Vec .d3 L} {g : TJConf (V .d3 L) → ℝ}
open Outside (enlargedCorners lossRegion)
variable {l : ℕ} {μ δ c₅ : ℝ} {W : Window} {T : SpinTable .d3 L}
  {D : Cells .d3 L (polaronR .d3 U) w} {a : V .d3 L} {P : Recorded .d3 L n}

theorem empty_on_surface (hu : 0 < U) (hbuf : buffer .d3 U ≤ G.q)
    (hb : 0 < b) (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (t : Draw .d3 G.q)
    (hP : (G.cleared s t hu (Pure (d := .d3) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph 3 L) g) (hp : CellParams L p l) (hτ : 0 < τ)
    (hT : T.Realizes G hp hτ (G.lowSide s t)ᶜ (projectedFamily (numbered P) g) D W μ δ η)
    (hw : 1 ≤ w) (hη : 0 < η) (hd : 4*D.k ≤ 3*G.q)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (ha : a ∈ surfaceCubes .d3 G.q (G.dense s r)) :
    let hv := validCellParams_iff_cellParams.mpr hp
    let F := projectedFamily (numbered P) g
    recordEmpty hv hτ G.q D η F a ≤
      (216*b + (8/rhoStarConst .d3)*(40/w)^3*(2*η)) * G.scale U 0 ^ 3 +
      (8/rhoStarConst .d3) *
        ∑ z ∈ enlargedCorners .d3 L G.q 1 a, recordBeta hv hτ G.q D η F z := by
  intro hv F
  have ht : Tracks T P g := hT.positions
  have hf (i) (hi : 0 < T.ν.weight i) (z) (hz : z ∈ enlargedCorners .d3 L G.q 1 a) :
      1-b ≤ cubeOcc (T.row i).raw G.grid (polaronR .d3 U) z := by
    obtain ⟨hc,hk⟩ := G.surface_full hr hM ha hz
    have hc' := (Finset.mem_filter.mp hc).1
    exact G.raw_full hu hb hs ho hc hk
      (G.conditioned hu hbuf t hn hP hg ht hc' (G.full_close hc' hk)) hi
  have h := T.ν.mean_le fun i hi =>
    Outside.raw_empty_le G.grid (Nat.le_of_dvd (NeZero.pos L) G.grid.divides)
      hb.le (polaronR_pos .d3 hu) hw (show 0 ≤ 2*η by positivity)
      D hd (Finset.mem_filter.mp ha).1 (T.row i).raw (T.row i).low (hf i hi)
  simp only [Law.mean_add,Law.mean_const,Law.mean_scale,Law.mean_sum] at h
  dsimp only [hv,F]
  simp_rw [← hT.empty,← hT.bad,G.scale_base]
  norm_num [Dim.toNat] at h
  exact h

end ExactHubbard.Layout
