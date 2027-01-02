-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from the planar estimates listed in NOTICE. Earlier Apache-licensed portions retain that license.
module

public import HubbardPlane.Flip.Dipole
import all HubbardPlane.Flip.Dipole
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000

namespace HubbardPlane

open MeasureTheory
open HubbardTexture (TorMom latHat)
open UnitAddTorus (mFourier)
open scoped ComplexConjugate

def kappaSharp : ℝ := 1/(Real.pi-2)
def alphaSharp : ℝ := kappaSharp/(1+kappaSharp)
lemma kappaSharp_pos : 0 < kappaSharp := one_div_pos.mpr (by linarith [Real.pi_gt_three])
lemma kappaSharp_le : kappaSharp ≤ 1 :=
  (div_le_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi-2)).mpr (by linarith [Real.pi_gt_three])
lemma alphaSharp_eq : alphaSharp = 1/(Real.pi-1) := by
  have hp := kappaSharp_pos
  have h : 0 < Real.pi-1 := by linarith [Real.pi_gt_three]
  rw [alphaSharp,div_eq_div_iff (by positivity) h.ne']
  have he : kappaSharp*(Real.pi-2) = 1 := div_mul_cancel₀ _ (by linarith [Real.pi_gt_three])
  linarith only [he]

/-- The sharp dipole coefficient follows from the integral before decimal rounding. -/
theorem dipole_sharp (u : Z2 → ℂ) (hu : u.support.Finite) :
    kappaSharp * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
      ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  have hpi' : 4 / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hcoef : 0 ≤ 2 - 4 / Real.pi := by linarith
  have hsum : dipSz u ≤ (2 - 4 / Real.pi) * ∑ a, fullEn (parP u a) := by
    unfold dipSz
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have h := dipole_full (parP u a) (parP_support u hu a) a
    obtain ⟨hp, hm⟩ := parP_values u a
    have hv : parP u a (ez a) - parP u a (-ez a) = u (ez a) - u (-ez a) := by
      rw [hp, hm]
      ring
    rw [hv] at h
    exact h
  have hbound : dipSz u ≤ (2 - 4 / Real.pi) * (freeEn u + dipSz u / 2) :=
    hsum.trans (mul_le_mul_of_nonneg_left (dp_par_en u hu) hcoef)
  have hp : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have hm := mul_le_mul_of_nonneg_left hbound Real.pi_pos.le
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ Real.pi_pos.ne'] at hm
  change kappaSharp * dipSz u ≤ freeEn u
  rw [kappaSharp,one_div,inv_mul_le_iff₀ hp]
  linarith only [hm]

end HubbardPlane
