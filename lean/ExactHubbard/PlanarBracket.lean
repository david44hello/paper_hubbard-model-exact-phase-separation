-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarAllowance
public import ExactHubbard.PlanarRecord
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

def planarBill (s : G.Record) (r : ℕ) (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (W : Window) (R μ δ τ C₂ : ℝ) (π : Law (Region .d2 L)) (B : Region .d2 L)
    (F : Heat.Family (Fin n) .d2 L) :=
  let A := Heat.hotCore .d2 L G.q G.M R C₂ (G.phase s .full) F r
  π.mean (layerPrice p p₁ l l₁ W G.q R μ δ τ Bᶜ A F) +
    heatPayment .d2 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F +
    ((1/441:ℝ)/4) * ∑ Q ∈ G.earning s r R C₂ F, familyExcess p₁ l₁ G.q W R F Q

def PlanarBound (H : Contacts Z U b) (W : Window) (C₁ Cw C₂ a ε η μ δ τ x : ℝ)
    (hu : 0 < U) (hq : 2 ≤ G.q) (p p₁ l l₁ : ℕ) [NeZero p] [NeZero p₁]
    (K : Cells .d2 L (polaronR .d2 U) w) : Prop :=
  ∀ {n r : ℕ} {s : G.Record} {ψ : Vec .d2 L} {c₅ : ℝ}
    {P : Recorded .d2 L n} {g : TJConf (V .d2 L) → ℝ},
  10 ≤ r → r+10 ≤ G.M → s ∈ G.leaves → ¬ G.Solid s →
  G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d2 G.q,
  let f := G.cleared s t hu (Pure (d := .d2) ψ hn)
  f.RecordedBy P → IsLocalGauge (torusGraph 2 L) g →
  ∀ κ : V .d2 L → ℝ, (∀ y, κ y ∈ Set.Icc (0:ℝ) (U/4)) →
  let O := G.dense s r
  let π := Exterior.law hq p l O
  let B := G.lowSide s t
  let F := projectedFamily (numbered P) g
  G.planarBill s r p p₁ l l₁ W (polaronR .d2 U) μ δ τ C₂ π B F ≤
  π.mean (fun I => net H ε f κ I + projectedEnergy P U (exchangeDensity 2) H.m (I ∪ B)ᶜ) +
    PlanarCost.interfaceCost p p₁ l l₁ G.q W K C₁ Cw C₂ b τ η O F +
    a * G.scale U 0 * G.payment U s ψ +
    3 * nearDoublons (d := .d2) U (G.nearSites s) ψ / 128 + x * volume .d2 U L

lemma planar_arithmetic {X Y T E B D P A J K m V a z x u s : ℝ}
    (h₁ : 0 ≤ X + T + D/128 + x*V)
    (h₂ : Y + J - m*K + z ≤ E + B + P + u)
    (h₃ : A ≤ J - m*K + D/128)
    (h₄ : B ≤ a/2 * s * w)
    (h₅ : P ≤ a/2 * s * w + D/128)
    (h₆ : u ≤ x*V) :
    Y + A + z ≤ X + E + T + a*s*w + 3*D/128 + 2*x*V := by
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

set_option maxHeartbeats 2100000 in
theorem planar_bracket {C₂₀ : ℝ} (hbase : 1 ≤ C₂₀) :
    ∃ C₂ : ℝ, C₂₀ ≤ C₂ ∧ ∀ᶠ U : ℝ in atTop,
      ∀ (hu : 0 < U) {L p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁] (G : Layout .d2 L)
      {W : Window} {C₁ Cw C₀ b w η ε μ δ τ x a y : ℝ} {Z : Interaction .d2} {H : Contacts Z U b}
      {K : Cells .d2 L (polaronR .d2 U) w},
      let R := polaronR .d2 U
      Regime Z U ε b C₀ y H → 0 < a → 0 < w → 0 < x → 8 ≤ x*(L:ℝ) →
      Z.BoundsAt U C₀ ε L → LayerConditions L p p₁ l l₁ G.q W R w H.m μ δ τ →
      PlanarAllowance G.M a R U δ (G.scale U 0) →
      ∀ hq : 2 ≤ G.q, Comparison H ε C₁ Cw C₂ τ η x hq p p₁ l l₁ W K →
        G.PlanarBound H W C₁ Cw C₂ a ε η μ δ τ (2*x) hu hq p p₁ l l₁ K := by
  obtain ⟨C₂,h₂,hheat⟩ := heat_power .d2 hbase
  refine ⟨C₂,h₂,?_⟩
  have h₂' := zero_lt_one.trans_le (hbase.trans h₂)
  filter_upwards [hheat,eventually_ge_atTop (128 * (272*(Dim.d2.toNat:ℝ)))] with U hhot hU
  intro hu L p p₁ l l₁ instL ip ip₁ G W C₁ Cw C₀ b w η ε μ δ τ x a y Z H K R hreg ha hw hx h8 hZ
    hc hallow hq hcomp
  have hb : b ∈ Set.Ioc (0:ℝ) (1/8) :=
    ⟨hreg.density.1,hreg.density.2.trans (by norm_num)⟩
  have hR := polaronR_pos .d2 hu
  have h3 : 3 ≤ L := le_trans (by decide : 3 ≤ 4) hc.even.1
  intro n r s ψ c₅ P g hr hrM hleaf hns ho hn t f hP hg κ hκ O π B F
  have hshape : SurfaceLaw .d2 R w 10 G.q O π :=
    Exterior.shape G.grid hc.small hc.geometry.fine_small hc.geometry.surface (G.phase s .full) r
  have h₁ := G.planar_near hZ hu hU hq hx.le hcomp hns hn hr (by omega) hg t hκ
    hc.small hc.geometry.fine_small hP
  have h₂ := G.planar_record hu rfl hw h₂' hc hq hr hrM t hP hg
  have h₃ := hhot G h3 hr hrM hallow.scale hreg.right hu hb hleaf ho hn t hP hg
  have h₄ := G.planar_boundary h3 hr hrM t hw hR hn hshape hallow.surface
  have h₅ := G.planar_cost hu hreg.radius ha hc.tolerance.1 hb hleaf ho hn hallow (by omega) t hP hg
  dsimp only at h₂
  rw [Law.mean_add] at h₂ ⊢
  exact planar_arithmetic h₁ h₂ h₃ h₄ h₅ (planar_end h8)

end ExactHubbard.Layout
