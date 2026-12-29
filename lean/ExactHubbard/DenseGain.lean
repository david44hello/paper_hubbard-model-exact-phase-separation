-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PadMean
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c c₅ C C₀ ε ζ δ : ℝ} {ψ : Vec d L}
    {Z : Interaction d} {H : Contacts Z U b}

/-- The remaining gain per low-side shift. The same cleared state
is used for all radii and for every draw of the dense surface. Only
one realization is needed after taking the mean on the dense side. -/
def Gain (H : Contacts Z U b) (ε c c₅ δ : ℝ) (hu : 0 < U) : Prop :=
  ∀ s ∈ G.leaves, ¬ G.Solid s →
  ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
  ∀ ψ : Vec d L, G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw d G.q,
    let A := G.lowSide s t
    let g := G.cleared s t hu (Pure (d := d) ψ hn)
    ∃ n : ℕ, ∃ R : Recorded d L n, g.RecordedBy R ∧
      ∃ r : ℕ, 10 ≤ r ∧ r + 5 ≤ G.M ∧ ∃ I, G.NearDense s r I ∧
        4 * interface d b (G.scale U 0) c * G.payment U s ψ ≤
          net H ε g κ I + projectedEnergy R U (exchangeDensity d.toNat) H.m (I ∪ A)ᶜ +
          nearDoublons (d := d) U (G.nearSites s) ψ / 32 + δ * volume d U L

structure Prepared (H : Contacts Z U b) (ε C₀ ζ c C : ℝ) : Prop where
  regime : Regime Z U ε b C₀ ζ H
  finite : Z.BoundsAt U C₀ ε L
  size : 3 ≤ L
  repulsion : Budget d U C₀
  project : AllowsProjection d C₀ U
  pad : 128 * (548 * (d.toNat:ℝ)) ≤ U
  boundary : 256 * (1+padFactor d) ≤ U
  surface : 256 * (1+C) ≤ U
  wide : 15 ≤ G.M
  base : 10 ≤ G.scale U 0
  error : ε + 1/polaronR d U ≤ b
  slopes : H.m-H.m' ≤ 1/G.scale U 0
  fee : projectionFee d G.M (G.scale U 0) C₀ ε U ≤ interface d b (G.scale U 0) c
  small : (sparseFactor d C + padPrice d) * b ≤ c * b ^ ((d.toReal-1)/d.toReal)

lemma after_clear (hp : G.Prepared H ε C₀ ζ c C) {hu : 0 < U}
    (hg : G.Gain H ε c c₅ δ hu) (hs : s ∈ G.leaves) (hm : ¬ G.Solid s)
    {κ : V d L → ℝ} (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (t : Draw d G.q) :
    let f := Pure (d := d) ψ hn
    3 * interface d b (G.scale U 0) c * G.payment U s ψ +
      net H ε f κ (G.lowSide s t) ≤
    grand Z U H.a₀ H.m Finset.univ κ ψ + H.p * volume d U L +
      cost (d := d) U ε κ Finset.univ + δ * volume d U L +
      6 / 128 * nearDoublons (d := d) U (G.nearSites s) ψ +
      stripFactor d * stripCount U (G.lowSide s t) f := by
  intro f
  have h := hp.regime
  have hbuf := buffer_fits h.radius (by rw [← G.scale_base]; exact hp.base :
    10 ≤ (G.q:ℝ)/polaronR d U)
  have hq : 2 ≤ G.q := (by unfold buffer; omega : 2 ≤ buffer d U).trans hbuf
  obtain ⟨n,R,hrec⟩ := recorded_exists f
  obtain ⟨n',R',hrec',r,hr,hr',I,hi,hgain⟩ := hg s hs hm κ hk ψ ho hn t
  have h₁ := G.net_split h hp.repulsion hp.project hp.fee hp.size hp.finite hq
    hs ho hn hrec hr hr' hi t κ hk
  have hμ : H.m ∈ Set.Icc (0:ℝ) (kappaConst d + 1) :=
    ⟨h.left.trans (Contacts.ordered (H := H) h.density),h.right⟩
  have h₂ := G.cleared_projected hp.repulsion.1 hu h.radius hp.pad hp.size hq hμ
    hrec hrec' hr hr' hi (exchangeDensity d.toNat)
  have h₃ : net H ε (G.cleared s t hu f) κ I = net H ε f κ I := by
    rw [net,net,(G.cleared_same hu hbuf hi hr t f).energy Z U H.a₀ H.m
      (κ := κ) (κ' := κ) (fun _ _ => rfl)]
  dsimp only at h₁ h₂
  rw [h₃] at hgain
  rw [pure_D U _ hn] at hgain h₁ ⊢
  dsimp only [f] at hgain h₁ h₂ ⊢
  linarith only [hgain,h₁,h₂]

end ExactHubbard.Layout
