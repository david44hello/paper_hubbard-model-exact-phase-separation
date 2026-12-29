-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CountCharge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface HubbardCoexistence.Phys
open scoped Classical

/-- The lower fraction need only be positive at the fixed value of U. -/
def fraction (d : Dim) (U b : ℝ) :=
  6*b*rhoStarConst d / (rhoStarConst d + polaronR d U ^ d.toNat)

variable {d : Dim} {U b c₅ : ℝ}

lemma fraction_pos (d : Dim) (hU : 0 < U) (hb : 0 < b) : 0 < fraction d U b := by
  have := HubbardSurface.polaronR_pos d hU
  have := Sec1.rhoStarConst_pos d
  unfold fraction
  positivity

namespace Layout
variable {L : ℕ} [NeZero L] (G : Layout d L)

lemma split_charge {s : G.Record} {X : Occupation d L}
    (hu : 0 < U) (hb : 0 < b) (hm : G.amplitude U b c₅ s X ≠ 0) :
    (1-2*b) * rhoStarConst d * volume d U L -
      ((1-2*b) * rhoStarConst d + polaronR d U ^ d.toNat) *
        (((G.centers 0 \ G.fullSet s).card:ℝ) * G.scale U 0 ^ d.toNat) ≤
      (torusSites d L:ℝ) - X.card := by
  have hsub : G.fullSet s ⊆ G.centers 0 := Finset.filter_subset _ _
  have hpart : ((G.centers 0 \ G.fullSet s).card:ℝ) + (G.fullSet s).card =
      (G.centers 0).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hq : (G.q:ℝ)^d.toNat = polaronR d U ^ d.toNat * G.scale U 0 ^ d.toNat := by
    rw [← mul_pow,scale,sideAt,G.base,one_mul,
      mul_div_cancel₀ _ (HubbardSurface.polaronR_pos d hu).ne']
  have ha := G.total_full hu hb hm
  have hc : ∑ _a ∈ G.centers 0 \ G.fullSet s, -((G.q:ℝ)^d.toNat) ≤
      ∑ a ∈ G.centers 0 \ G.fullSet s, G.cubeCharge X a :=
    Finset.sum_le_sum fun _ hx => G.crude_bound X (Finset.mem_sdiff.mp hx).1
  have h := add_le_add hc ha
  rw [Finset.sum_sdiff hsub,G.total_charge,
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,hq] at h
  rw [← G.base_volume U,← hpart]
  exact le_trans (le_of_eq (by ring)) h

lemma sector_floor {s : G.Record} {X : Occupation d L}
    (hu : 0 < U) (hb : 0 < b) (hm : G.amplitude U b c₅ s X ≠ 0)
    (hX : (torusSites d L:ℝ) - X.card ≤ upper d b * volume d U L) :
    fraction d U b * volume d U L ≤
      G.lowVolume U s + G.scale U 0 ^ d.toNat * G.pay U s X (G.centers 0) := by
  have hr := Sec1.rhoStarConst_pos d
  have hR := HubbardSurface.polaronR_pos d hu
  have hs : 0 < G.scale U 0 :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive 0) G.grid.positive)) hR
  apply le_trans _ (G.missing_volume hu s X)
  rw [fraction,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have h := (G.split_charge hu hb hm).trans hX
  unfold upper at h
  linarith only [h,show 0 ≤ b * rhoStarConst d *
    (((G.centers 0 \ G.fullSet s).card:ℝ) * G.scale U 0 ^ d.toNat) by positivity]

theorem expected_floor (hu : 0 < U) (hb : 0 < b) (c₅ : ℝ)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1)
    (hX : ∀ X, ψ X ≠ 0 → (torusSites d L:ℝ) - X.card ≤ upper d b * volume d U L)
    {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    fraction d U b * volume d U L ≤ G.expectedLow U b c₅ ψ +
      G.scale U 0 ^ d.toNat * ℓ^d.toNat * G.expectedPay U b c₅ ψ := by
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (HubbardSurface.polaronR_pos d hu) _)
  refine G.average_floor U b c₅ ψ hn _ _ (mul_pos (fraction_pos d hu hb) hv).le ?_
  intro s _ X hx hm
  refine (G.sector_floor hu hb hm (hX X hx)).trans (add_le_add_right ?_ _)
  have hs : 0 < G.scale U 0 :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive 0) G.grid.positive))
      (HubbardSurface.polaronR_pos d hu)
  apply mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (pow_pos hs _).le (one_le_pow₀ hℓ))
  unfold pay
  apply add_nonneg
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

end Layout
end ExactHubbard
