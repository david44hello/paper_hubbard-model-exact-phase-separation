-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ScaleTransfer
public import FixedU.PadTransfer
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U t ε : ℝ} {P : Setup d ν} {W : Plan P U}

lemma Plan.padded_band (W : Plan P U) {L M h : ℕ} [NeZero L] [NeZero M]
    (hρ : holeDensity d L h ∈ Band d U ν)
    (hv : (torusSites d L:ℝ) ≤ torusSites d M)
    (hv' : (torusSites d M:ℝ) < 2 * torusSites d L) :
    (h:ℝ) / volume d U M ∈ Set.Icc (lower d P.b) (upper d P.b) := by
  have hr := polaronR_pos d W.pos
  have hv₁ : 0 < volume d U L := div_pos (torusSites_pos_real d) (pow_pos hr _)
  have hv₂ : 0 < volume d U M := div_pos (torusSites_pos_real d) (pow_pos hr _)
  have hρ' : (h:ℝ) / volume d U L ∈ Set.Icc (ν * rhoStarConst d) ((1-ν)*rhoStarConst d) := by
    have hl := mul_le_mul_of_nonneg_right hρ.1 (pow_pos hr d.toNat).le
    have hu := mul_le_mul_of_nonneg_right hρ.2 (pow_pos hr d.toNat).le
    rw [mul_assoc,scaling d W.pos] at hl
    rw [mul_assoc (1-ν),scaling d W.pos] at hu
    rw [volume,div_div_eq_mul_div,mul_div_right_comm]
    exact ⟨hl,hu⟩
  have h₁ : volume d U L ≤ volume d U M := div_le_div_of_nonneg_right hv (by positivity)
  have h₂ : volume d U M ≤ 2 * volume d U L := by
    unfold volume
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hv'.le (by positivity)
  have hcrit := Sec1.rhoStarConst_pos d
  constructor
  · rw [le_div_iff₀ hv₂,lower]
    have hb := mul_le_mul_of_nonneg_left h₂ (mul_pos P.hb.1 hcrit).le
    have hlow := mul_le_mul_of_nonneg_right
      (show 2*P.b ≤ ν by linarith only [P.hb.1,P.hν]) (mul_pos hcrit hv₁).le
    linarith only [hb,hlow,(le_div_iff₀ hv₁).mp hρ'.1]
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hv₁ h₁).trans
      (hρ'.2.trans (mul_le_mul_of_nonneg_right
        (by linarith only [P.hb.1,P.hν] : 1-ν ≤ 1-8*P.b) hcrit.le))

namespace Scale
variable (T : Scale W t)

def Divisible (T : Scale W t) (ε : ℝ) :=
  ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → T.Q ∣ L →
    ∀ h ≤ torusSites d L, (h:ℝ) / volume d U L ∈ Set.Icc (lower d P.b) (upper d P.b) →
    ∀ ψ : Vec d L, ψ ∈ sectorH d L h → ‖ψ‖ = 1 →
    expect (hubbardModelOp (torusGraph d.toNat L) U) ψ ≤ rawH d L U h + η * torusSites d L →
    ∑ z, middle (d := d) (pureOp ψ) ν ν T.ℓ T.Q z ≤ ε/4 * torusSites d L

/-- Pass from the divisible tori to every sufficiently large even torus.
The new sites carry one electron each. This preserves the number of holes. -/
theorem extend (he : 0 < ε) (ht : T.Divisible ε) : Separated d U ν ε t := by
  obtain ⟨η,hη,hgood⟩ := ht
  refine ⟨T.ℓ,T.size,T.Q,T.Qpos,T.side_eq,?_⟩
  filter_upwards [pad_uniform d T.Qpos W.pos (half_pos hη),seam_small d (padConst d) (half_pos hη),
    seam_small d (padConst d * T.Q) (half_pos he),
    (Pad.volume_ratio d T.Qpos).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    (Pad.next_top T.Qpos).eventually hgood] with L hraw hcost hbad hratio hlarge
  intro inst hL hqL h hh hρ ρ hg O hO
  let M := Pad.nextSide T.Q L
  have hlm : L < M := Pad.side_lt T.Qpos L
  have hM := Pad.even_next T.Qpos hL
  let _ : NeZero M := ⟨even_size_ne_zero hM⟩
  have hN := torusSites_pos_real d (L := L)
  have hv : (torusSites d L:ℝ) ≤ torusSites d M :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left hlm.le _)
  have hv' : (torusSites d M:ℝ) < 2 * torusSites d L := (div_lt_iff₀ hN).mp hratio
  have hrho := W.padded_band hρ hv hv'
  have hu := mul_le_mul_of_nonneg_right (hraw hL h hh) hN.le
  change (rawHub d U L h - rawHub d U M h * ((torusSites d M:ℝ) / torusSites d L)) *
    torusSites d L ≤ _ at hu
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hN.ne'] at hu
  apply mixed_bound hg _ O hO.1
  intro ψ hψ
  obtain ⟨χ,hχ,h1,hen,hcount⟩ := hubbard_pad_general d hlm hh hψ.1 hψ.2.1
  have hnear : expect (hubbardModelOp (torusGraph d.toNat M) U) χ ≤
      rawH d M U h + η * torusSites d M := by
    refine (hen U).trans ?_
    rw [hψ.2.2,← raw_actual U hh,raw_from_centered,raw_from_centered]
    linarith only [hu,hcost,mul_le_mul_of_nonneg_left hv hη.le]
  have hm := hlarge hM (Pad.side_dvd T.Q L) h (hh.trans (Nat.cast_le.mp hv)) hrho χ hχ h1 hnear
  rw [show Fintype.card (V d L) = torusSites d L from card_site d.toNat L]
  exact (hcount T.Qpos hqL ν ν T.ℓ).trans (by
    linarith only [hm,hbad,mul_le_mul_of_nonneg_left hv'.le he.le])

end Scale

end ExactHubbard.Space
