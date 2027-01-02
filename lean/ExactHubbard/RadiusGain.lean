-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GoodRadius
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb Join Leaf Restore
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c c₅ K γ τ ε ζ δ : ℝ} {ψ : Vec d L}
    {Z : Interaction d} {H : Contacts Z U b}

/-- The charge profile is chosen once, after the low shift and before
the radius. The layer cost and the gain may each depend on the radius. -/
def AtRadius (H : Contacts Z U b) (ε c c₅ δ τ K γ : ℝ) (hu : 0 < U) : Prop :=
  ∀ s ∈ G.leaves, ¬ G.Solid s →
  ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
  ∀ ψ : Vec d L, G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw d G.q,
    let A := G.lowSide s t
    let f := G.cleared s t hu (Pure (d := d) ψ hn)
    ∃ g : V d L → ℝ, (∀ x, 0 ≤ g x) ∧ (∀ x ∈ G.eligible s, g x ≤ 2 * G.scale U 0^d.toNat) ∧
      ∀ r : ℕ, 10 ≤ r → r+10 ≤ G.M →
      ∃ π : Law (Region d L), (∀ I, 0 < π.weight I → G.NearDense s r I) ∧
      ∃ n : ℕ, ∃ R : Recorded d L n, f.RecordedBy R ∧
        6 * interface d b (G.scale U 0) c * G.payment U s ψ + γ * (∑ a ∈ G.earns s r, g a) ≤
        π.mean (fun I => net H ε f κ I +
          projectedEnergy R U (exchangeDensity d.toNat) H.m (I ∪ A)ᶜ) +
          G.chargePrice s r U τ K g + nearDoublons (d := d) U (G.nearSites s) ψ / 32 +
          δ * volume d U L

theorem gain_of_radius (hu : 0 < U) (hM : 20 ≤ G.M)
    (hk : 0 ≤ K) (hc : 0 ≤ γ) (ht : 0 ≤ τ) (hz : 147456*K ≤ γ * G.scale U 0)
    (hprice : radiusAllowance d G.M τ K ≤ 2 * c * b^((d.toReal-1)/d.toReal))
    (h : G.AtRadius H ε c c₅ δ τ K γ hu) : G.Gain H ε c c₅ δ hu := by
  intro s hs hm κ hk' ψ ho hn t A f
  obtain ⟨g,hg,hcap,hz'⟩ := h s hs hm κ hk' ψ ho hn t
  obtain ⟨r,hr,hM',havg⟩ := G.good_radius s hu hM hn hk hc ht hz hprice g hg hcap
  obtain ⟨π,hπ,n,R,hrec,hcost⟩ := hz' r hr hM'
  let E := fun I => net H ε f κ I + projectedEnergy R U (exchangeDensity d.toNat) H.m (I ∪ A)ᶜ
  obtain ⟨I,hI,hbest⟩ := TruncatedPair.Law.exists_le_mean π (fun I => (-1:ℝ) * E I)
  rw [Law.mean_scale] at hbest
  refine ⟨n,R,hrec,r,hr,by omega,I,hπ I hI,?_⟩
  dsimp only [E,A,f] at hbest ⊢
  linarith only [hbest,havg,hcost]

end ExactHubbard.Layout
