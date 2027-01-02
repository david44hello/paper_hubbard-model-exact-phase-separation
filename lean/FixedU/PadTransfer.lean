-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HPad
public import FixedU.ScaleCombine
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
variable {d : Dim} {q : ℕ} {U ν ε ℓ : ℝ}

/-- It suffices to control all translated origins on sufficiently large
divisible tori and states within the indicated energy tolerance. -/
def DivisibleBound (d : Dim) (q : ℕ) (U ν ε ℓ : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ h ≤ torusSites d L, (h:ℝ) ≤ edge d U ν * torusSites d L →
    ∀ ψ : Vec d L, NearGround (d := d) U h ψ →
    (∑ z : V d L, middle (d := d) (pureOp ψ) ν ε ℓ q z) ≤ ε/4 * torusSites d L

theorem all_volumes (hU : 0 < U) (he : 0 < ε) (hq : 0 < q)
    (ht : DivisibleBound d q U ν ε ℓ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L →
      ∀ h ≤ torusSites d L, (h:ℝ) ≤ edge d U ν * torusSites d L →
      ∀ ρ : Op d L, IsHubbardGround d L U h ρ →
      ∀ O : SetOfSites d L, Division (d := d) ε q O →
      ∃ z : V d L, fraction (d := d) ρ ν ε ℓ q O z ≤ ε := by
  have hr : 0 < remainder U := Real.exp_pos _
  filter_upwards [pad_uniform d hq hU (half_pos hr),seam_small d (padConst d) (half_pos hr),
    seam_small d (padConst d * q) (half_pos he),
    (Pad.volume_ratio d hq).eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),
    (Pad.next_top hq).eventually ht] with L hraw hcost hbad hratio hlarge
  intro inst hL hqL h hh hρ ρ hg O hO
  let M := Pad.nextSide q L
  have hlm : L < M := Pad.side_lt hq L
  have hM := Pad.even_next hq hL
  let _ : NeZero M := ⟨even_size_ne_zero hM⟩
  have hN := torusSites_pos_real d (L := L)
  have hN' := torusSites_pos_real d (L := M)
  have hv : (torusSites d L:ℝ) ≤ torusSites d M :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left hlm.le _)
  have hv' : (torusSites d M:ℝ) < 2 * torusSites d L := (div_lt_iff₀ hN).mp hratio
  have hcut := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hρ) hN
  have hrho := hρ.trans (mul_le_mul_of_nonneg_left hv hcut)
  have hu := mul_le_mul_of_nonneg_right (hraw hL h hh) hN.le
  change (rawHub d U L h - rawHub d U M h * ((torusSites d M:ℝ) / torusSites d L)) *
    torusSites d L ≤ _ at hu
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hN.ne'] at hu
  apply mixed_translate hg _ O hO.1
  intro ψ hψ
  obtain ⟨χ,hχ,h1,hen,hcount⟩ := hubbard_pad_general d hlm hh hψ.1 hψ.2.1
  have hnear : NearGround (d := d) U h χ := by
    refine ⟨hχ,h1, (hen U).trans ?_⟩
    rw [hψ.2.2,← raw_actual U hh,raw_from_centered,raw_from_centered]
    linarith only [hu,hcost,mul_le_mul_of_nonneg_left hv hr.le]
  have hm := hlarge hM (Pad.side_dvd q L) h (hh.trans (Nat.cast_le.mp hv)) hrho χ hnear
  have hcard : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  rw [hcard]
  exact (hcount hq hqL ν ε ℓ).trans (by
    linarith only [hm,hbad,mul_le_mul_of_nonneg_left hv'.le he.le])

end FixedU
