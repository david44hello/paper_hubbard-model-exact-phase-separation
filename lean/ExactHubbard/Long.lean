-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Rates
public import ExactHubbard.Matched
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped Classical
variable {d : Dim} {L : ℕ} [NeZero L] {U κ θ η : ℝ}

def moment (θ : ℝ) (A : Family d L) (x : V d L) :=
  ∑ S : SetOfSites d L, if x ∈ S then
    ((S.card:ℝ)^4 + Real.exp (θ * S.card)) * onorm (d := d) (A S) else 0

lemma moment_cut {F W : Family d L} {A B : ℝ} (x : V d L) (hF : weight κ F ≤ A)
    (hW : weight 1 W ≤ B) (hk : 0 < κ) (ht : θ ≤ κ) (h1 : κ ≤ 1) :
    moment θ (keep (L-1) (F+W)) x ≤ (24/κ^4 + 1)*A + 25*B := by
  have per {T : Family d L} {c a : ℝ} (hc : 0 < c) (ha : θ ≤ c) (h : weight c T ≤ a) :
      moment θ T x ≤ (24/c^4 + 1)*a := by
    have ho := weight_at ((weight_mono ha T).trans h) x
    have hm := fourth_moment h hc x
    rw [add_mul,one_mul]
    apply le_trans _ (add_le_add hm ho)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    split <;> simp [add_mul]
  have hf := per hk ht hF
  have hw := per zero_lt_one (ht.trans h1) hW
  norm_num at hw
  apply le_trans _ (add_le_add hf hw)
  unfold moment
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [keep]
    split
    · rw [Pi.add_apply]
      unfold onorm
      rw [map_add]
      exact norm_add_le _ _
    · simp only [onorm,map_zero,norm_zero]
      positivity
  · simp

lemma beyond {W : Probe d} {S : SetOfSites d L} (hs : W.range < S.card) :
    terms W L S = 0 := by
  rw [terms,W.finite _ hs]
  simp [localTerm]

lemma probe_weight {W : Probe d} {r : ℕ} (hw : Allowed W r η)
    (hL : IsEvenTorusSize L) (hsize : 2*r < L) :
    weight 2 (terms W L) ≤ Real.exp (2*r) * η := by
  refine Finset.sup'_le _ _ fun x _ => ?_
  have hb := (hw.2 L hL hsize).2.2.2 x
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · by_cases hc : S.card ≤ r
    · gcongr
      · exact onorm_nonneg _
    · rw [beyond (hw.1.trans_lt (lt_of_not_ge hc))]
      simp [onorm]
  · simp

/-- The perturbation itself has fixed range. Only its change under the
rotation requires the variable decay rate. -/
lemma long_bound {C c D : ℝ} {r : ℕ} {A B X W : Family d L}
    (hc : 0 < c) (hC : 0 < C) (hD : Rates.base c C ≤ D) (hu : 0 < U)
    (hl : 1 ≤ Real.log U) (hz : Real.log U^4/U ≤ 1) (hk : c/Real.log U ≤ κ)
    (hk' : κ ≤ 1) (hr : rate d U ≤ κ) (he : 0 ≤ η)
    (hA : weight κ (A - second d L U) ≤ C/U^2) (hB : weight κ B ≤ 1/U^2)
    (hW : weight 2 W ≤ Real.exp (2*r) * (η/U))
    (hX : weight κ X ≤ C/U * weight 2 W) (x : V d L) :
    moment (rate d U) (keep (L-1) ((A - second d L U + B + X) + W)) x ≤
      (D * Real.log U ^ 4 / U + Rates.probe c C r * η) * exchangeJ U := by
  have hp := (div_pos hc (zero_lt_one.trans_le hl)).trans_le hk
  have h₁ := (weight_add κ _ _).trans (add_le_add hA hB)
  have h₂ := (weight_add κ _ _).trans (add_le_add h₁
    (hX.trans (mul_le_mul_of_nonneg_left hW (by positivity))))
  have h₃ := (weight_mono (by norm_num : (1:ℝ) ≤ 2) W).trans hW
  exact (moment_cut x h₂ h₃ hp hr hk').trans (Rates.combined hc hC hD hu hl hz hk he)

lemma volume_tail {κ : ℝ} (d : Dim) (hk : 0 < κ) (B : ℝ) :
    Tendsto (fun L : ℕ => (torusSites d L:ℝ) * (B * Real.exp (-(κ*((L-1:ℕ):ℝ)))))
      atTop (𝓝 0) := by
  have hx := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d.toNat : ℝ) κ hk).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := hx.mul_const (B * Real.exp κ)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with L hL
  simp only [Function.comp_apply, torusSites,Nat.cast_pow,Real.rpow_natCast,
    Nat.cast_sub hL, Nat.cast_one]
  rw [show -(κ*((L:ℝ)-1)) = -κ*L+κ by ring, Real.exp_add]
  ring

end ExactHubbard
