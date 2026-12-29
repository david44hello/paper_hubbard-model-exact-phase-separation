-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The Dist estimates for complex amplitudes.
module

public import FixedU.FiveEnergy
public import WeakExchange.AbsorbDist
import all WeakExchange.AbsorbDist
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

namespace Grid
variable {d : Dim} {L q : ℕ} [NeZero L] (D : Grid d L q)
def complexPayment (J : ℝ) (u : Sites d L → Kind) (f : CWave d L) : ℝ :=
  ∑ η, ‖f η‖ ^ 2 * D.pay J u (holes η)

lemma complexPayment_nonneg {J : ℝ} (hJ : 0 < J) (u : Sites d L → Kind) (f : CWave d L) :
    0 ≤ D.complexPayment J u f := by
  simpa [complexPayment,payment] using D.payment_nonneg hJ u (fun η => ‖f η‖)
end Grid

namespace Absorb.ZCase
variable {d : Dim} {L q : ℕ} [NeZero L]
/-- Under `D.complexAllowed J b M u f`, every corner with `1 ≤ dist ≤ M` has been read and is `.full`. -/
lemma full_of_withinDist (D : Grid d L q) {J b : ℝ} {M : ℕ}
    {u : Sites d L → Kind} {f : CWave d L} (hf : D.complexAllowed J b M u f)
    {a : Sites d L} (ha : a ∈ corners d L q)
    (hM : withinDist d L q u M a) (hrich : (u a).rich) :
    u a = .full := by
  obtain ⟨y, hy, hny, hdist⟩ := hM
  have hnear : near (d := d) q M y a := by
    unfold near
    rwa [Whitney.torusMaxDist_comm]
  have hread : u a ≠ .unread := hf.2 y hy hny a ha hnear
  exact hrich.resolve_right hread

lemma full_near_collarBoundary (D : Grid d L q) {J b : ℝ} {M r : ℕ}
    (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : CWave d L} (hf : D.complexAllowed J b M u f)
    {w a : Sites d L} (hw : w ∈ collarBoundary d q (outerRegion d L q u r))
    (ha : a ∈ neighborhood d q 2 w) :
    u a = .full := by
  have hwc : w ∈ corners d L q := collarBoundary_subset_corners D.divides _ hw
  have hac : a ∈ corners d L q := neighborhood_subset_corners D.divides hwc ha
  have hdist : torusMaxDist a w ≤ 2 * q :=
    (mem_neighborhood_iff D.positive D.divides hwc hac).mp ha
  obtain ⟨hin, hout⟩ := collarBoundary_outerRegion_dist D.positive D.divides u (by omega) hw
  have ha_in : withinDist d L q u ((r + 4) + 2) a :=
    withinDist_step (by rwa [Whitney.torusMaxDist_comm]) hin
  have ha_M : withinDist d L q u M a :=
    withinDist_mono (by omega : (r + 4) + 2 ≤ M) ha_in
  have ha_rich : (u a).rich := by
    by_contra hnr
    have h0 : withinDist d L q u 0 a := (withinDist_zero_iff hac).mpr hnr
    have hw2 : withinDist d L q u 2 w := by
      simpa using withinDist_step hdist h0
    exact hout (withinDist_mono (by omega : 2 ≤ r - 4) hw2)
  exact full_of_withinDist D hf hac ha_M ha_rich

section PaymentCounts

variable {d : Dim} {L q M : ℕ} [NeZero L] {J b : ℝ}

/-- Homogeneous weighted cube count `#𝒮 = ∑_{a ∈ S} (‖f‖² + ⟨u_a⟩_f)` of Section 4.4 / Section 6. -/
def cubeWeight (D : Grid d L q) (J : ℝ) (f : CWave d L) (S : Finset (Sites d L)) : ℝ :=
  ∑ a ∈ S, (nsq f + ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ))

lemma cubeWeight_nonneg (D : Grid d L q) (hJ : 0 < J) (f : CWave d L)
    (S : Finset (Sites d L)) :
    0 ≤ cubeWeight D J f S := by
  refine Finset.sum_nonneg fun a _ => add_nonneg (nsq_nonneg f) ?_
  exact Finset.sum_nonneg fun ξ _ => mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a (holes ξ))

lemma card_mul_nsq_le_cubeWeight (D : Grid d L q) (hJ : 0 < J) (f : CWave d L)
    (S : Finset (Sites d L)) :
    (S.card : ℝ) * nsq f ≤ cubeWeight D J f S := by
  calc
    (S.card : ℝ) * nsq f = ∑ _a ∈ S, nsq f := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ cubeWeight D J f S := Finset.sum_le_sum fun a _ =>
        le_add_of_nonneg_right (Finset.sum_nonneg fun ξ _ =>
          mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a (holes ξ)))

lemma cubeWeight_mono (D : Grid d L q) (hJ : 0 < J) (f : CWave d L)
    {S T : Finset (Sites d L)} (hST : S ⊆ T) :
    cubeWeight D J f S ≤ cubeWeight D J f T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun a _ _ =>
    add_nonneg (nsq_nonneg f) (Finset.sum_nonneg fun ξ _ =>
      mul_nonneg (sq_nonneg _) (D.occ_nonneg hJ a (holes ξ)))

/-- Homogeneous form of Lemma 3.3(c) (`Crowding.lemma_3_3_c`), valid for arbitrary `nsq f`
without dividing by `‖f‖²`. -/
theorem collar_card_mul_nsq_le (D : Grid d L q) (hJ : 0 < J)
    (u : Sites d L → Kind) (f : CWave d L) (r : ℕ) :
    ((collar d L q r u).card : ℝ) * nsq f ≤
      ((2 : ℝ) * r + 1) ^ d.toNat * D.complexPayment J u f := by
  unfold nsq Grid.complexPayment
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have hc := lemma_3_3_c D hJ u (holes ξ) r
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖f ξ‖)
  linarith [show ((2 : ℝ) * r + 1) ^ d.toNat * D.pay J u (holes ξ) * ‖f ξ‖ ^ 2 =
    ((2 : ℝ) * r + 1) ^ d.toNat * (‖f ξ‖ ^ 2 * D.pay J u (holes ξ)) by ring]

/-- Homogeneous boundary count `#∂𝒪_r · ‖f‖² ≤ (2r + 9)^d · Pay` for `4 ≤ r`. -/
theorem collarBoundary_card_mul_nsq_le (D : Grid d L q) (hJ : 0 < J)
    (u : Sites d L → Kind) (f : CWave d L) {r : ℕ} (hr : 4 ≤ r) :
    ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) * nsq f ≤
      ((2 : ℝ) * r + 9) ^ d.toNat * D.complexPayment J u f := by
  have hsub := collarBoundary_subset_collar D.positive D.divides u hr
  have hcard : ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) ≤
      ((collar d L q (r + 4) u).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  calc
    ((collarBoundary d q (outerRegion d L q u r)).card : ℝ) * nsq f
      ≤ ((collar d L q (r + 4) u).card : ℝ) * nsq f :=
        mul_le_mul_of_nonneg_right hcard (nsq_nonneg f)
    _ ≤ ((2 : ℝ) * ((r + 4 : ℕ) : ℝ) + 1) ^ d.toNat * D.complexPayment J u f :=
        collar_card_mul_nsq_le D hJ u f (r + 4)
    _ = ((2 : ℝ) * r + 9) ^ d.toNat * D.complexPayment J u f := by
        push_cast; ring

/-- Homogeneous form of Equation (6.1) second inequality (`Weighted.weighted_collar`),
valid for any state `f` (arbitrary `nsq f`) satisfying `D.complexAllowed J b M u f`. -/
theorem active_cubeWeight_le (D : Grid d L q) (hJ : 0 < J) (hb : b ≤ 1)
    {u : Sites d L → Kind} {f : CWave d L} (hf : D.complexAllowed J b M u f) :
    cubeWeight D J f (active d L q M u) ≤
      (4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * width d J q ^ d.toNat) *
        D.complexPayment J u f := by
  let C := 4 * ((2 : ℝ) * M + 1) ^ d.toNat + 1 + 2 * width d J q ^ d.toNat
  have hrew : cubeWeight D J f (active d L q M u) =
      ∑ ξ, ‖f ξ‖ ^ 2 * ∑ a ∈ active d L q M u, (1 + D.occ J a (holes ξ)) := by
    unfold cubeWeight nsq
    symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
  rw [hrew, Grid.complexPayment, Finset.mul_sum]
  refine Finset.sum_le_sum fun ξ _ => ?_
  by_cases h0 : f ξ = 0
  · simp [h0]
  · have hreal : D.allowed J b M u (fun η => ‖f η‖) :=
      ⟨fun η hη => hf.1 η (by simpa using hη),hf.2⟩
    have hw := D.weighted_configuration hJ hb hreal (ξ := ξ) (norm_ne_zero_iff.mpr h0)
    have hm := mul_le_mul_of_nonneg_left hw (sq_nonneg ‖f ξ‖)
    linarith [show ‖f ξ‖ ^ 2 * (C * D.pay J u (holes ξ)) =
      C * (‖f ξ‖ ^ 2 * D.pay J u (holes ξ)) by ring]

end PaymentCounts

end Absorb.ZCase
end WeakExchange
