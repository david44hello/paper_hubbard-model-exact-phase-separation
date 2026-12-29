-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowBlocks
public import ExactHubbard.PhaseBand
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb Join Leaf
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {A : SetOfSites d L} {ψ : Vec d L} {U b c₅ : ℝ} {r : ℕ}

lemma low_on_band (hu : 0 < U) (hb : 0 < b) (hs : s ∈ G.leaves)
    {X : Occupation d L} (hx : G.Fits b U s X) (hr : r ≤ G.M) :
    ∑ a ∈ G.band s .void r, G.cubeCharge X a ≤
      (G.collar s r).card * (lower d b / 6 * G.scale U 0 ^ d.toNat) := by
  have hp := Sec1.rhoStarConst_pos d
  have hv := G.positive_scale hu 0
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (show G.band s .void r ⊆ G.collar s r from Finset.filter_subset _ _)
    (fun _ _ _ => by unfold lower; positivity))
  refine Finset.sum_le_sum fun a ha => ?_
  obtain ⟨hcol,hk⟩ := Finset.mem_filter.mp ha
  have hc := (Finset.mem_filter.mp hcol).1
  have ht := (G.read_collar hs (G.collar_mono s hr hcol)).2
  have hl : G.tag s 0 a = .low := by
    rw [hk] at ht
    cases he : G.tag s 0 a <;> simp [markKind,he] at ht ⊢
  have h₁ := hx 0 (Nat.zero_le _) a hc
  simp only [hl,margin,pow_zero,show (2:ℝ)-1 = 1 by norm_num,one_mul] at h₁
  rw [G.charge_eq hu X hc,lower]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h₁).2 (by positivity :
    0 ≤ rhoStarConst d * G.scale U 0 ^ d.toNat)]

def lowFee (d : Dim) (b z : ℝ) :=
  collarFactor d 14 * (lower d b / 6 * z ^ d.toNat)

lemma low_defects (hu : 0 < U) (hb : 0 < b) (hs : s ∈ G.leaves)
    (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (hM : 15 ≤ G.M)
    (ha : ∀ x ∈ A, G.fraction (G.band s .void 14) x = 1) :
    let f := Pure (d := d) ψ hn
    ∑ x ∈ A, count f x ≤ lowFee d b (G.scale U 0) * G.payment U s ψ +
      2 * f.avg (localDoublons (G.nearSites s)) := by
  intro f
  have ht : G.band s .void 14 ⊆ G.collar s 14 := Finset.filter_subset _ _
  apply (G.count_of_fraction hn (G.band_centers _ _ _) ha
    (fun _ => G.near_support ht hM)).trans
  apply add_le_add_left
  rw [payment,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hz : ψ X = 0
  · simp [hz]
  have hf := G.leaf_fits hb hs (show G.amplitude U b c₅ s X ≠ 0 from fun h => hz (ho X h))
  have h₁ := G.low_on_band hu hb hs hf (by omega : 14 ≤ G.M)
  have h₂ := G.collar_bound U s X (by decide : 1 ≤ 14)
  have hp := Sec1.rhoStarConst_pos d
  have hv := G.positive_scale hu 0
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ (by unfold lower; positivity))
  unfold lowFee collarFactor
  exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖ψ X‖)).trans_eq (by ring)

end ExactHubbard.Layout
