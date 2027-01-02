-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ProjectionPrice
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

/-- Transfer to the projected model in the gap between two interiors.
For fixed contour width and base side the coefficient η can be taken
arbitrarily small. The other error uses 1/128 of the nearby potential. -/
theorem contour_payment (h : Regime Z U ε b C₀ ζ H) (hb : Budget d U C₀)
    (hp : AllowsProjection d C₀ U)
    (hfee : projectionFee d G.M (G.scale U 0) C₀ ε U ≤ η)
    (hl : 3 ≤ L) (hz : Z.BoundsAt U C₀ ε L) (hq : 2 ≤ G.q)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    {R : Recorded d L n} (hrec : (Pure (d := d) ψ hn).RecordedBy R)
    (hgap : Gap (d := d) I A) (hr : r + 3 ≤ G.M)
    (hy : ∀ x ∈ (I ∪ A)ᶜ, G.foot x ∈ G.collar s r)
    (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) :
    let f := Pure (d := d) ψ hn
    f.energy Z U H.a₀ H.m I κ + f.energy Z U H.a₀ H.m A κ +
      projectedEnergy R U (exchangeDensity d.toNat) H.m (I ∪ A)ᶜ ≤
    grand Z U H.a₀ H.m Finset.univ κ ψ + η * G.payment U s ψ +
      nearDoublons (d := d) U (G.nearSites s) ψ / 128 := by
  intro f
  let Y := (I ∪ A)ᶜ
  let N := expandTwo (d := d) Y
  let D := f.avg (localDoublons (G.nearSites s))
  let K := shortFactor d C₀ / polaronR d U ^ d.toNat
  have hu : 0 < U := by linarith only [h.large]
  have he : 0 ≤ ε := h.small.1
  have hc := h.positive
  have hk₀ : 0 ≤ K := by
    have hR := polaronR_pos d hu
    unfold K shortFactor; positivity
  have hμ := h.left.trans (Contacts.ordered (H := H) h.density)
  have h₁ := to_projected h.large hb hc.le hμ hl h.bounds H.limit.1 hz hgap
    hrec (Finset.Subset.refl N) κ (fun x => (hk x).2)
  have heq : (Pure (d := d) ψ hn).energy Z U H.a₀ H.m Finset.univ κ =
      grand Z U H.a₀ H.m Finset.univ κ ψ := by
    change (∑ _ : Fin 1, grand Z U H.a₀ H.m Finset.univ κ ψ) = _
    rw [Fin.sum_univ_one]
  rw [heq] at h₁
  apply h₁.trans
  have hn' := G.expanded_collar hq hy
  have hv := (region_subset hu (G.sites_near (by omega) hy)).trans
    (G.volume_price hu s (by omega) hn)
  have hd : f.avg (localDoublons N) ≤ D := D_subset f (G.sites_near (by omega) hn')
  have hd' := projection_doublons h.radius hc hp (D_pos f (G.nearSites s))
  have hsum := G.defects_in_collar hu ⟨h.density.1,by linarith only [h.density.2]⟩
    hs ho hn (by omega) hn'
  have hpay := mul_le_mul_of_nonneg_right hfee (G.payment_nn U s ψ)
  rw [pure_D U _ hn]
  unfold projectionFee at hpay
  dsimp only [N,Y,D,f,K] at *
  linarith only [hpay,hd',mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*ε),
    mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 272*(d.toNat:ℝ)*polaronR d U^2),
    mul_le_mul_of_nonneg_left hsum hk₀]

end ExactHubbard.Layout
