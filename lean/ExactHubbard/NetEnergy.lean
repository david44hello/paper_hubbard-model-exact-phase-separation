-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.DenseShape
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
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {I A : SetOfSites d L} {ψ : Vec d L} {U b c₅ ε C₀ η ζ : ℝ}
  {Z : Interaction d} {H : Contacts Z U b}

lemma volume_split (hu : 0 < U) (h : Disjoint I A) :
    regionVol (d := d) U I + regionVol (d := d) U A ≤ volume d U L := by
  have h₁ := region_subset hu (Finset.subset_univ (I ∪ A))
  rwa [regionVol,Finset.card_union_of_disjoint h,Nat.cast_add,add_div,regionVol,sites_card] at h₁

lemma cost_split (U ε : ℝ) {κ : V d L → ℝ} (hk : ∀ x, 0 ≤ κ x) (h : Disjoint I A) :
    cost (d := d) U ε κ I + cost (d := d) U ε κ A ≤ cost (d := d) U ε κ Finset.univ := by
  rw [cost,cost,cost,← mul_add,← Finset.sum_union h]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => hk _)) (by positivity)

theorem net_split (h : Regime Z U ε b C₀ ζ H) (hb : Budget d U C₀)
    (hp : AllowsProjection d C₀ U)
    (hfee : projectionFee d G.M (G.scale U 0) C₀ ε U ≤ η)
    (hl : 3 ≤ L) (hz : Z.BoundsAt U C₀ ε L) (hq : 2 ≤ G.q)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    {R : Recorded d L n} (hrec : (Pure (d := d) ψ hn).RecordedBy R)
    (hr : 10 ≤ r) (hr' : r+5 ≤ G.M) (hi : G.NearDense s r I)
    (t : Draw d G.q) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) :
    let f := Pure (d := d) ψ hn
    let A := G.lowSide s t
    net H ε f κ I + projectedEnergy R U (exchangeDensity d.toNat) H.m (I ∪ A)ᶜ +
      net H ε f κ A ≤
    grand Z U H.a₀ H.m Finset.univ κ ψ + H.p * volume d U L +
      cost (d := d) U ε κ Finset.univ + η * G.payment U s ψ +
      nearDoublons (d := d) U (G.nearSites s) ψ / 128 := by
  have hg := G.dense_gap hi hr t
  have hu : 0 < U := by linarith only [h.large]
  have h₁ := G.contour_payment h hb hp hfee hl hz hq hs ho hn hrec hg
    (r := r+2) (by omega) (fun _ => G.complement_collar hi hr t) κ hk
  have h₂ := cost_split (d := d) U ε (fun x => (hk x).1) hg.disjoint
  have h₃ := mul_le_mul_of_nonneg_left (volume_split hu hg.disjoint) h.pressure.1
  dsimp only [net] at h₁ ⊢
  linarith only [h₁,h₂,h₃]

end ExactHubbard.Layout
