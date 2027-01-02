-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SnappedUnion
public import ExactHubbard.FamilyMoments
public import ExactHubbard.RegisterEmpty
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
open WeakExchange.Geometry
variable {μ δ K γ c c₅ : ℝ} {W : Window}

def meshLaw (d : Dim) (L p l : ℕ) [NeZero L] : Law (PartSample d.toNat L p l) where
  weight _ := (Fintype.card (PartSample d.toNat L p l):ℝ)⁻¹
  nonnegative _ := by positivity
  total := by
    have hz : (Fintype.card (PartSample d.toNat L p l):ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel₀ hz]

lemma mesh_mean {d : Dim} {l : ℕ} (v : PartSample d.toNat L p l → ℝ) :
    (meshLaw d L p l).mean v = (∑ ω, v ω) / (Fintype.card (PartSample d.toNat L p l):ℝ) := by
  simp only [meshLaw,Law.mean,← Finset.mul_sum,div_eq_inv_mul]

def meshBill {l : ℕ} (hp : CellParams L p l) (W : Window) (R μ δ τ : ℝ)
    {ι : Type} [Fintype ι] (B : Region .d3 L) (F : Heat.Family ι .d3 L) (A : Region .d3 L)
    (π : Law (Region .d3 L)) :=
  (meshLaw .d3 L p l).mean fun ω =>
    let _ : Flex.Mesh := Flex.jitterMesh (validCellParams_iff_cellParams.mpr hp) ω
    π.mean (G.layerBill W l R μ δ τ B F A)

/-- The one-body comparison to be proved on the finite mesh average.
The spin reading and the profile z are chosen before the radius. -/
def MeshGain (W : Window) (C C₀ C₂ U b c c₅ w ς ζ η μ δ x K γ : ℝ) (hu : 0 < U)
    (hτ : 0 < τ) (hq : 2 ≤ G.q) (hp : CellParams L p (Exterior.side (polaronR .d3 U)))
    (D : Cells .d3 L (polaronR .d3 U) w) : Prop :=
  ∀ s ∈ G.leaves, ¬ G.Solid s →
  ∀ ψ : Vec .d3 L, G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d3 G.q,
  ∀ {n : ℕ} {P : Recorded .d3 L n} {g : TJConf (V .d3 L) → ℝ},
  (G.cleared s t hu (Pure (d := .d3) ψ hn)).RecordedBy P →
  IsLocalGauge (torusGraph 3 L) g →
  ∃ z : V .d3 L → ℝ, (∀ a, 0 ≤ z a) ∧ (∀ a ∈ G.eligible s, z a ≤ 2 * G.scale U 0 ^ 3) ∧
    ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
    let R := polaronR .d3 U
    let O := G.dense s r
    let π := Exterior.law hq p (Exterior.side R) O
    let B := G.lowSide s t
    let F := projectedFamily (numbered P) g
    let A := Heat.hotCore .d3 L G.q G.M R C₂ (G.phase s .full) F r
    let hv := validCellParams_iff_cellParams.mpr hp
    7 * interface .d3 b (G.scale U 0) c * G.payment U s ψ +
      γ * (∑ a ∈ G.earns s r, z a) +
      interfaceCost C C₀ C₂ b w ς ζ η R G.q O D hv hτ F ≤
    G.meshBill hp W R μ δ τ B F A π +
      heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F +
      G.chargePrice s r U (priceTarget .d3 b c) K z +
      nearDoublons (d := .d3) U (G.nearSites s) ψ / 128 + x * volume .d3 U L

lemma mesh_arithmetic {I P E J T B H A D x V : ℝ}
    (h : B + H ≤ E + T + I*P + 3*D/128 + 2*x*V)
    (hg : 7*I*P + J + T ≤ B + H + A + D/128 + x*V) :
    6*I*P + J ≤ E + A + D/32 + 3*x*V := by
  linarith only [h,hg]

set_option maxHeartbeats 1700000 in
theorem radius_of_mesh (hL : IsEvenTorusSize L) (hu : 0 < U) (hw : 0 < w)
    (hτ : 0 < τ) (hq : 2 ≤ G.q)
    (hp : CellParams L p (Exterior.side (polaronR .d3 U)))
    (hl : 8*Exterior.side (polaronR .d3 U) ≤ G.q)
    (hcoll : 10*w*polaronR .d3 U + 6*(Exterior.side (polaronR .d3 U):ℝ) ≤ G.q)
    (D : Cells .d3 L (polaronR .d3 U) w) (hd : D.k ∣ G.q) (hoff : D.offset = 0)
    (hbound : ∀ ω : PartSample Dim.d3.toNat L p (Exterior.side (polaronR .d3 U)),
      let _ : Flex.Mesh := Flex.jitterMesh (validCellParams_iff_cellParams.mpr hp) ω
      G.MeasuredBound H W C C₀ C₂ (interface .d3 b 1 c) ε w ς ζ η μ δ (2*x) hu hτ hq)
    (hgain : G.MeshGain W C C₀ C₂ U b c c₅ w ς ζ η μ δ x K γ hu hτ hq hp D) :
    G.AtRadius H ε c c₅ (3*x) (priceTarget .d3 b c) K γ hu := by
  intro s hs hns κ hκ ψ ho hn t B f
  obtain ⟨n,P,hP⟩ := recorded_exists f
  obtain ⟨g,hg⟩ := exists_localGauge (torusGraph 3 L) (torus_bipartite 3 L hL.2)
  obtain ⟨z,hz,hcap,hg'⟩ := hgain s hs hns ψ ho hn t hP hg
  refine ⟨z,hz,hcap,?_⟩
  intro r hr hrM
  let R := polaronR .d3 U
  let l := Exterior.side R
  let π := Exterior.law hq p l (G.dense s r)
  refine ⟨π,fun I hi => G.near_snapped hp hl hi,n,P,hP,?_⟩
  have hu' := G.snapped_union (s := s) hq hp hl hw (polaronR_pos .d3 hu) hcoll hr hrM t
  have h := (meshLaw .d3 L p l).mean_le fun ω _ =>
    hbound ω hp D hd hoff hr hrM hs hns ho hn t hP hg κ hκ hu'
  rw [Law.mean_add,Law.mean_const,Law.mean_const] at h
  have he : interface .d3 b 1 c * G.scale U 0 ^ 2 = interface .d3 b (G.scale U 0) c := by
    simp [interface,Dim.toNat]
  rw [he] at h
  exact mesh_arithmetic h (hg' r hr hrM)

end ExactHubbard.Layout
