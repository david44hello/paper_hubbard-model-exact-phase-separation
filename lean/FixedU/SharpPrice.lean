-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HardCount
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Count
variable {d : Dim} {L q k r M : ℕ} [NeZero L] {J b ε : ℝ}

/-- This coefficient only depends on the continuum side s, not the lattice
period. This matters when the repulsion and the tested side both grow. -/
def factor (d : Dim) (s : ℝ) (r : ℕ) :=
  (2:ℝ)^d.toNat * (6 * relativeFactor d r + (7 + 6 * s ^ d.toNat))

lemma factor_pos (d : Dim) {s : ℝ} (hs : 0 < s) (r : ℕ) : 0 < factor d s r := by
  have := relativeFactor_pos d r
  unfold factor
  positivity

theorem test_price (D : Grid d L q) (hj : blockSide q (k+r) ∣ L)
    (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8) (hm : enoughInside d b q k r)
    (hε : 0 < ε) {st : PlanState d L} {X : Finset (Sites d L)}
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    {z p : Sites d L} (hp : p ∈ corners d L (blockSide q (k+r)))
    (hz : z ∈ cube (blockSide q (k+r)) p)
    (hmid : hardMiddle d J b ε (blockSide q (k+r)) z X) :
    ((4:ℝ)^(k+r))^d.toNat ≤ factor d (width d J q) r * 4^(k+r) /
      (ε * levelGap b k) * D.payOn J st.u X (cubes3 d L q (k+r) p) := by
  let A := cubes3 d L q (k+r) p
  let F := ((A.filter fun a => (st.u a).rich).card:ℝ)
  let P := D.payOn J st.u X A
  let γ := levelGap b k
  let s := width d J q
  let B := (4:ℝ)^(k+r)
  let ρ := rhoStarConst d
  have hk : blockSide q k ∣ L := (blockSide_dvd_of_le q (Nat.le_add_right k r)).trans hj
  have hn := D.test_nonfull hk hj hJ hb hb' hm hcl hfit hp hz hmid.2
  have hF : γ * F ≤ relativeFactor d r * B * P :=
    rich_times_gap (Nat.cast_nonneg _) hn (D.cubes3_isoperimetric hJ hj hp st.u X)
  have hγ : 0 < γ := levelGap_pos hb k
  have hγ' : γ ≤ B :=
    (levelGap_le_one hb.le (by linarith) k).trans (one_le_pow₀ (by norm_num))
  have hP : 0 ≤ P := D.payOn_nonneg hJ _ _ _
  have hρ : 0 < ρ := Sec1.rhoStarConst_pos d
  have hs : 0 < s := div_pos (Nat.cast_pos.mpr D.positive) (polaronR_pos d (by positivity))
  have hlow := hmid.1.trans (triple_bound D hJ hb hb' hcl hfit (Nat.le_add_right k r) hj hp hz)
  rw [width_blockSide, Scale.length, mul_pow] at hlow
  have h0 : ε * B^d.toNat ≤ 2^d.toNat * (6*F + (7+6*s^d.toNat) * P) := by
    apply le_of_mul_le_mul_left _ (show 0 < ρ * s^d.toNat by positivity)
    change ε * (ρ * (s^d.toNat * B^d.toNat)) ≤
      2^d.toNat * (ρ * s^d.toNat) * (6*F + (7+6*s^d.toNat) * P) at hlow
    linarith only [hlow]
  change B^d.toNat ≤ factor d s r * B / (ε*γ) * P
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hε hγ)]
  calc
    _ = γ * (ε * B^d.toNat) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h0 hγ.le
    _ = 2^d.toNat * (6*(γ*F) + γ*((7+6*s^d.toNat)*P)) := by ring
    _ ≤ 2^d.toNat * (6*(relativeFactor d r * B * P) + B*((7+6*s^d.toNat)*P)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
        (mul_le_mul_of_nonneg_right hγ' (by positivity))) (by positivity)
    _ = _ := by unfold factor; ring

end Count

end FixedU
