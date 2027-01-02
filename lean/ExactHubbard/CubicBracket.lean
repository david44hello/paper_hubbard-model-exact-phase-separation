-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubicAllowance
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

def MeasuredBound [Flex.Mesh] (H : Contacts Z U b)
    (W : Window) (C C₀ C₂ a ε w ς ζ η μ δ x : ℝ) (hu : 0 < U) (hτ : 0 < τ) (hq : 2 ≤ G.q) :=
  let R := polaronR .d3 U
  let l := Exterior.side R
  ∀ {p n r : ℕ} {s : G.Record} {ψ : Vec .d3 L} {c₅ : ℝ}
    {P : Recorded .d3 L n} {g : TJConf (V .d3 L) → ℝ},
  ∀ (hp : CellParams L p l) (K : Cells .d3 L R w), K.k ∣ G.q → K.offset = 0 →
  10 ≤ r → r+10 ≤ G.M → s ∈ G.leaves → ¬ G.Solid s →
  G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d3 G.q,
  let f := G.cleared s t hu (Pure (d := .d3) ψ hn)
  f.RecordedBy P → IsLocalGauge (torusGraph 3 L) g →
  ∀ κ : V .d3 L → ℝ, (∀ y, κ y ∈ Set.Icc (0:ℝ) (U/4)) →
  let O := G.dense s r
  let π := Exterior.law hq p l O
  let B := G.lowSide s t
  G.DualSurface s r B π →
  let F := projectedFamily (numbered P) g
  let A := Heat.hotCore .d3 L G.q G.M R C₂ (G.phase s .full) F r
  let hv := validCellParams_iff_cellParams.mpr hp
  π.mean (G.layerBill W l R μ δ τ B F A) +
    heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F ≤
  π.mean (fun I => net H ε f κ I + projectedEnergy P U (exchangeDensity 3) H.m (I ∪ B)ᶜ) +
    interfaceCost C C₀ C₂ b w ς ζ η R G.q O K hv hτ F +
    a * G.scale U 0 ^ 2 * G.payment U s ψ +
    3 * nearDoublons (d := .d3) U (G.nearSites s) ψ / 128 + x * volume .d3 U L

lemma bracket_arithmetic {X Y T E B D P A J K m V a s x : ℝ}
    (h₁ : 0 ≤ X + T + D/128 + x*V)
    (h₂ : Y + J - m*K ≤ E + B + P + x*V)
    (h₃ : A ≤ J - m*K + D/128)
    (h₄ : B ≤ a/2 * s^2 * w)
    (h₅ : P ≤ a/2 * s^2 * w + D/128) :
    Y + A ≤ X + E + T + a*s^2*w + 3*D/128 + 2*x*V := by
  linarith only [h₁,h₂,h₃,h₄,h₅]

set_option maxHeartbeats 2200000 in
theorem cubic_bracket {C₂₀ : ℝ} (hbase : 1 ≤ C₂₀) :
    ∃ C' C₂ : ℝ, 0 < C' ∧ C₂₀ ≤ C₂ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (hu : 0 < U) {q N : ℕ} [NeZero N] (W : Window)
      {C C₀ b w ς ζ η ε μ δ δ' τ CII x a y : ℝ} {Z : Interaction .d3} {H : Contacts Z U b},
      let R := polaronR .d3 U
      let l := Exterior.side R
      Regime Z U ε b C₀ y H → 0 < a → 0 < w → Exterior.Geometry R w q l N →
      1/2 ≤ W.α → W.stop ≤ q → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → ∀ hτ : 0 < τ,
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 → 0 < x →
      0 ≤ CII → |H.m - R^2*μ| ≤ δ' →
      smallKinetic C' CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Flex.Mesh] (G : Layout .d3 L),
        G.q = q → Z.BoundsAt U C₀ ε L → Flex.fixed L q l W R δ' CII →
        CubicAllowance G.M a R U (contourPrice C' R μ δ G.q l) (G.scale U 0) →
        ∀ hq : 2 ≤ G.q, PhysicalComparison H C C₀ C₂ ε w ς ζ η x hτ hq L →
        G.MeasuredBound H W C C₀ C₂ a ε w ς ζ η μ δ (2*x) hu hτ hq := by
  obtain ⟨C',hc',hlayer⟩ := cubic_layer
  obtain ⟨C₂,h₂,hheat⟩ := heat_power .d3 hbase
  refine ⟨C',C₂,hc',h₂,?_⟩
  have h₂' := zero_lt_one.trans_le (hbase.trans h₂)
  filter_upwards [hheat,eventually_ge_atTop (128 * (272*(Dim.d3.toNat:ℝ)))] with U hhot hU
  intro hu q N inst W C C₀ b w ς ζ η ε μ δ δ' τ CII x a y Z H R l hreg ha hw hgeo hα hstop hs
    hd hd1 hd' hd1' hτ hbond hx hII hsl hkin hcost
  have hb : b ∈ Set.Ioc (0:ℝ) (1/8) :=
    ⟨hreg.density.1,hreg.density.2.trans (by norm_num)⟩
  have hR := polaronR_pos .d3 hu
  have hloop := (le_add_of_nonneg_left (show 0 ≤ 21*w*R by unfold R; positivity)).trans hgeo.loop
  have hred := hlayer W hα hgeo.read hgeo.pos hgeo.fine hloop hstop hu hb.1 hb.2 rfl hs
    hd hd1 hd' hd1' hτ hbond hx hII hsl hkin hcost
  filter_upwards [hred,eventually_ge_atTop 3] with L hL h3
  intro instL mesh G heq hZ hfix hallow hq hc
  subst q
  unfold MeasuredBound
  intro R' l' p n r s ψ c₅ P g hp K hk hoff hr hrM hleaf hns ho hn t f hP hg κ hκ
    O π B hsurf F A hv
  have h₁ := G.cubic_near hZ hu hU hq hτ hx.le hc hns hn hr (by omega) hg t hκ hp hgeo.fine K hk hoff hP
  have h₂ := hL G rfl hfix hp hw hgeo.surface h₂' hq hr hrM hleaf ho hn t hP hg hsurf
  have h₃ := hhot G h3 hr hrM hallow.scale hreg.right hu hb hleaf ho hn t hP hg
  have h₄ := G.cubic_boundary h3 (by omega) hR hn hsurf hallow.surface
  have h₅ := G.cubic_cost (s := s) hu hreg.radius ha hn hallow
  dsimp only at h₂
  rw [Law.mean_add] at h₂ ⊢
  exact bracket_arithmetic h₁ h₂ h₃ h₄ h₅

end ExactHubbard.Layout
