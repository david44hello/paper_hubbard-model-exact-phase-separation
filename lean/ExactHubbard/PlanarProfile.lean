-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarLoss
public import ExactHubbard.HeatInvariant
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
variable {L n p r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {C C₀ b w ς ζ τ η C₂ U ε x : ℝ} {Z : Interaction .d2} {H : Contacts Z U b}
    {ψ : Vec .d2 L} {g : TJConf (V .d2 L) → ℝ}
open Outside (enlargedCorners lossRegion)
variable {l : ℕ} {μ δ c₅ : ℝ} {W : Window} {T : SpinTable .d2 L}
  {D : Cells .d2 L (polaronR .d2 U) w} {a : V .d2 L} {P : Recorded .d2 L n}
variable {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {R : ℝ}
  {t : Draw .d2 G.q} {β : Sites .d2 L → ℝ}

/-- The first cap includes the five-cube kinetic excess. The second cap
is applied to each measured pair before averaging. -/
def planePhysicalFee (R C₂ : ℝ) (F : Heat.Family ι .d2 L)
    (β : Sites .d2 L → ℝ) (a : Sites .d2 L) :=
  β a + max 0 (Heat.fiveEnergy .d2 R G.q F a - C₂ * ((G.q:ℝ)/R)^2)

def planeProfile (D : Cells .d2 L R w) (W : Window) (η C₂ : ℝ)
    (F : Heat.Family ι .d2 L) (β : Sites .d2 L → ℝ)
    (T : SpinTable .d2 L) (Y : Region .d2 L) :=
  D.pairedCharge W T.ν (fun i => (T.row i).cut Y) η C₂ G.q (G.planePhysicalFee R C₂ F β)

lemma planar_fee_nonneg (hb : ∀ a, 0 ≤ β a) (C₂ R : ℝ) (F : Heat.Family ι .d2 L)
    (a : Sites .d2 L) : 0 ≤ G.planePhysicalFee R C₂ F β a :=
  add_nonneg (hb a) (le_max_left _ _)

lemma planar_profile_bounds {D : Cells .d2 L R w} {Y : Region .d2 L}
    (hR : 0 < R) (hb : ∀ a, 0 ≤ β a) (a : Sites .d2 L) :
    G.planeProfile D W η C₂ F β T Y a ∈ Set.Icc (0:ℝ) (2*((G.q:ℝ)/R)^2) :=
  D.paired_bounds hR W _ _ _ _ _ _ a (G.planar_fee_nonneg hb _ _ _ _)

lemma planar_profile_cap {D : Cells .d2 L R w} {Y : Region .d2 L}
    (hR : 0 < R) (a : Sites .d2 L) :
    min (G.planePhysicalFee R C₂ F β a) (((G.q:ℝ)/R)^2) ≤ G.planeProfile D W η C₂ F β T Y a :=
  le_add_of_nonneg_right (T.ν.mean_nonneg fun i => le_min (D.charge_nonneg _ _ _ _ _ _) (by positivity))

lemma planar_boundary_is_full (hr : 10 ≤ r) (hrM : r+10 ≤ G.M) (ha : a ∈ G.boundarySet s r) :
    a ∈ G.collar s G.M ∧ G.kind s a = .full := by
  obtain ⟨z,hz,hza⟩ := Finset.mem_biUnion.mp ha
  have hzc := (Finset.mem_filter.mp hz).1
  have hac := neighborhood_subset_corners G.grid.divides hzc hza
  exact G.surface_full hr hrM hz (Finset.mem_filter.mpr
    ⟨hac,(mem_neighborhood_iff G.grid.positive G.grid.divides hzc hac).mp hza⟩)

def PlanarBoundaryFull (s : G.Record) (r : ℕ) (b R : ℝ) (T : SpinTable .d2 L) :=
  ∀ i, 0 < T.ν.weight i → ∀ a ∈ G.boundarySet s r,
    1-b ≤ cubeOcc (T.row i).raw G.grid R a

lemma planar_boundary_full (hu : 0 < U) (hbuf : buffer .d2 U ≤ G.q)
    (hb : 0 < b) (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (t : Draw .d2 G.q)
    (hP : (G.cleared s t hu (Pure (d := .d2) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph 2 L) g) (hT : Tracks T P g)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) :
    G.PlanarBoundaryFull s r b (polaronR .d2 U) T := by
  intro i hi a ha
  obtain ⟨hc,hk⟩ := G.planar_boundary_is_full hr hM ha
  have hc' := (Finset.mem_filter.mp hc).1
  exact G.raw_full hu hb hs ho hc hk
    (G.conditioned hu hbuf t hn hP hg hT hc' (G.full_close hc' hk)) hi

end ExactHubbard.Layout
