-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Aggregate
public import ExactHubbard.Cutoff
public import ExactHubbard.Maximal
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface
variable {d : Dim} {Z : Interaction d} {U b : ℝ}

namespace Contacts

theorem ordered {H : Contacts Z U b} (hb : b ∈ Set.Ioc (0:ℝ) (1/16)) :
    H.m' ≤ H.m := by
  have hρ := Sec1.rhoStarConst_pos d
  have hlt : lower d b < upper d b :=
    mul_lt_mul_of_pos_right (by linarith only [hb.2]) hρ
  by_contra! he
  have h := mul_pos (sub_pos.mpr he) (sub_pos.mpr hlt)
  linarith only [h, H.left.2 _ H.right.1, H.right.2 _ H.left.1]

theorem line {H : Contacts Z U b} (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hz : H.slopeCost = 0) : Straight H.E (lower d b) (upper d b) := by
  have hρ := Sec1.rhoStarConst_pos d
  have hlt : lower d b < upper d b :=
    mul_lt_mul_of_pos_right (by linarith only [hb.2]) hρ
  have hm : H.m = H.m' := by
    unfold slopeCost at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
      (by norm_num))).resolve_right (mul_pos hb.1 hρ).ne')
  refine ⟨H.m,H.p,chord H.convex H.left.1 H.right.1 hlt.le ?_ ?_ ?_⟩
  · intro y hy
    unfold p
    linarith only [H.right.2 y hy]
  · have hx := H.left.2 _ H.right.1
    rw [← hm] at hx
    unfold p
    linarith only [hx, H.right.2 _ H.left.1]
  · unfold p; ring

/-- Test the higher contact at each sufficiently large depth. The loss
per unit payment can grow as the volume of one top-level block. Its
side is chosen before the tolerance and the torus. -/
def Tests (H : Contacts Z U b) (S ρ c₅ : ℝ) (M : ℕ) : Prop :=
  ∃ s ∈ Set.Icc S (S+1), ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
    ∀ᶠ k : ℕ in atTop, ∃ ℓ ≥ s ^ (10 ^ k : ℕ), ∀ η : ℝ, 0 < η → ∀ N : ℕ,
    ∃ L : ℕ, ∃ _ : NeZero L, N ≤ L ∧ IsEvenTorusSize L ∧
    ∃ G : Layout d L, G.Canonical ∧ G.Suitable U S ρ M k ∧ G.scale U 0 = s ∧
      G.scale U k = ℓ ∧
    ∃ ψ : Vec d L, ‖ψ‖ = 1 ∧
      grand Z U H.a₀ H.m Finset.univ 0 ψ + H.p * volume d U L ≤ η * volume d U L ∧
      β * volume d U L ≤ G.expectedLow U b c₅ ψ + C * ℓ^d.toNat * G.expectedPay U b c₅ ψ

/-- At fixed U choose a depth first and a sufficiently large torus second.
There is no passage to infinite repulsion in this argument. -/
theorem cost_zero (H : Contacts Z U b) {S ρ c₅ c : ℝ} {M : ℕ}
    (hu : 0 < U) (hs : 1 ≤ S) (hb : b ∈ Set.Ioc (0:ℝ) (1/16)) (hc : 0 < c)
    (test : H.Tests S ρ c₅ M) {a : ℝ → ℕ → ℝ → ℝ}
    (hfast : ∀ s ∈ Set.Icc S (S+1), Fast s (a s))
    (bound : ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      IsEvenTorusSize L → ∀ G : Layout d L, G.Canonical → G.Suitable U S ρ M k →
      G.AllBound H c c₅ (a (G.scale U 0) k (G.scale U k)) δ) :
    H.slopeCost = 0 := by
  have hb' := hb.1
  have hnon : 0 ≤ H.slopeCost := div_nonneg
    (mul_nonneg (sub_nonneg.mpr (ordered (H := H) hb))
      (mul_pos hb' (Sec1.rhoStarConst_pos d)).le) (by norm_num)
  by_contra hz
  have hpos := lt_of_le_of_ne hnon (Ne.symm hz)
  obtain ⟨s,hS,β,C,hβ,hC,hprobe⟩ := test
  have hs' : 0 < s := zero_lt_one.trans_le (hs.trans hS.1)
  let w := interface d b s c / 2
  have hw : 0 < w := by unfold w interface; positivity
  let t := min H.slopeCost (w/C)
  have ht : 0 < t := lt_min hpos (div_pos hw hC)
  have hlo : t ≤ H.slopeCost := min_le_left _ _
  have hhi : t*C ≤ w := (le_div_iff₀ hC).mp (min_le_right _ _)
  let η := t*β/8
  have he : 0 < η := by unfold η; positivity
  obtain ⟨k,hk,ℓ,hgrow,probes⟩ := (((hfast s hS).2 d.toNat η he).and hprobe).exists
  let W := ℓ^d.toNat
  have hW : 1 ≤ W := one_le_pow₀ ((one_le_pow₀ (hs.trans hS.1)).trans hgrow)
  have hWp := zero_lt_one.trans_le hW
  have hδ := div_pos he hWp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (bound k (η/W) hδ)
  obtain ⟨L,inst,hL,hsize,G,hcut,hG,hq,hℓ,ψ,hψ,hnear,hpay⟩ := probes _ hδ N
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (HubbardSurface.polaronR_pos d hu) _)
  have ha : a s k ℓ ≤ η/W := (le_div_iff₀ hWp).mpr (hk _ hgrow)
  have hmain := hN L hL hsize G hcut hG ψ hψ
  rw [hq,hℓ] at hmain
  have hlow : 0 ≤ G.expectedLow U b c₅ ψ := by
    unfold Layout.expectedLow Layout.lowVolume
    rw [hq]
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hP : 0 ≤ G.expectedPay U b c₅ ψ := by
    unfold Layout.expectedPay Layout.payment Layout.pay
    refine Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun X _ =>
      mul_nonneg (sq_nonneg _) (add_nonneg ?_ ?_)
    · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity
  change H.slopeCost * _ + w * _ ≤ _ at hmain
  have hright := mul_le_mul_of_nonneg_right ha hv.le
  have hsmall : H.slopeCost * G.expectedLow U b c₅ ψ +
      w * G.expectedPay U b c₅ ψ ≤ (η/W) * (4*volume d U L) := by
    linarith only [hright,hmain,hnear]
  have hbound := mul_le_mul_of_nonneg_left hsmall hWp.le
  rw [← mul_assoc, mul_div_cancel₀ _ hWp.ne'] at hbound
  have hleft := mul_le_mul_of_nonneg_left hpay ht.le
  have hs₁ := mul_le_mul_of_nonneg_right
    (hlo.trans (le_mul_of_one_le_left hnon hW)) hlow
  have hs₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hWp.le) hP
  change t * (β * _) ≤ t * (G.expectedLow U b c₅ ψ + C*W*G.expectedPay U b c₅ ψ) at hleft
  have hneg : t*β*volume d U L ≤ 4*η*volume d U L := by
    linarith only [hleft, hs₁, hs₂, hbound]
  unfold η at hneg
  linarith only [hneg, mul_pos (mul_pos ht hβ) hv]

end Contacts

end ExactHubbard
