-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Transfer
public import FixedU.Decay
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

variable {d : Dim} {L : ℕ} [NeZero L]

/-- Averaging over origins gives a single translation for the entire family. -/
theorem translate_fraction (ρ : Op d L) (ν ε ℓ : ℝ) (q : ℕ) (O : SetOfSites d L)
    (hO : O.Nonempty) (b : ℝ)
    (h : ∑ x : V d L, middle (d := d) ρ ν ε ℓ q x ≤ (Fintype.card (V d L) : ℝ) * b) :
    ∃ z : V d L, fraction (d := d) ρ ν ε ℓ q O z ≤ b := by
  have ho : 0 < (O.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hO
  by_contra! hf
  let F := middle (d := d) ρ ν ε ℓ q
  have bad (z : V d L) : b * O.card < ∑ x ∈ O, F (x+z) := (lt_div_iff₀ ho).mp (hf z)
  have sumBad := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (V d L)))
    Finset.univ_nonempty (fun z _ => bad z)
  have shift (x : V d L) : (∑ z, F (x+z)) = ∑ z, F z := Equiv.sum_comp (Equiv.addLeft x) F
  rw [Finset.sum_comm] at sumBad
  simp only [shift,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sumBad
  change ∑ x, F x ≤ _ at h
  linarith only [sumBad, mul_le_mul_of_nonneg_left h ho.le]

/-- The probability of crossing a gap is bounded by the mean discrepancy. -/
theorem shifted_event {ι : Type} [Fintype ι] (w x y : ι → ℝ) (a b s : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : 0 < s) :
    (∑ i, if x i ∈ Set.Icc a b then w i else 0) ≤
      (∑ i, if y i ∈ Set.Icc (a-s) (b+s) then w i else 0) +
      (∑ i, w i * |x i - y i|) / s := by
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := div_nonneg (mul_nonneg (hw i) (abs_nonneg (x i-y i))) hs.le
  split_ifs with hx hy hy'
  · exact le_add_of_nonneg_right h0
  · rw [zero_add, le_div_iff₀ hs]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    by_contra! hf
    exact hy ⟨by linarith [hx.1,(abs_lt.mp hf).2],by linarith [hx.2,(abs_lt.mp hf).1]⟩
  · exact add_nonneg (hw i) h0
  · simpa using h0

/-- Uniform bound for the amplification of the energy error at the largest
allowed cube size. The factor two in the side gives a factor four here. -/
theorem amplified_error :
    Tendsto (fun U => (2 * Real.exp (exponent U))^2 * U * remainder U) atTop (𝓝 0) := by
  have h := (negligible_scaled 1 one_pos).const_mul 4
  rw [mul_zero] at h
  apply h.congr
  intro U
  unfold remainder
  rw [mul_pow, sq (Real.exp _)]
  calc
    _ = 4 * U * Real.exp (exponent U + exponent U + -3 * exponent U) := by
      rw [show exponent U + exponent U + -3 * exponent U = -1 * exponent U by ring]
      ring
    _ = _ := by rw [Real.exp_add,Real.exp_add]; ring

def spatialError (C U ℓ : ℝ) := C * (1/ℓ + ℓ^2 * U * remainder U + 1 / polaronR .d3 U ^ 2)

lemma long_scale : Tendsto (polaronR .d3) atTop atTop := by
  have h := (size_large .d3).comp small_exchange
  exact h.congr (fun U => by simp [Function.comp_apply, show 4 / exchangeJ U = U from exchange_of_inverse U])

theorem spatial_small {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ᶠ U : ℝ in atTop,
    ∀ t ∈ Set.Icc ℓ₀ (Real.exp (exponent U)), ∀ ℓ ∈ Set.Icc t (2*t), spatialError C U ℓ ≤ ε := by
  let b := ε / (3*C)
  have hb : 0 < b := by unfold b; positivity
  have hl := (tendsto_pow_atTop (n := 2) (by decide)).comp long_scale
  refine ⟨1/b,by positivity,?_⟩
  filter_upwards [amplified_error.eventually (gt_mem_nhds hb),
    hl.eventually_ge_atTop (1/b), eventually_gt_atTop (0:ℝ)] with U h1 h2 hU
  intro t ht ℓ hℓ
  have hlo := ht.1.trans hℓ.1
  have hpos := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/b) hlo
  have h3 : 1 / ℓ ≤ b := (div_le_iff₀ hpos).mpr (by linarith [(div_le_iff₀ hb).mp hlo])
  change 1/b ≤ polaronR .d3 U ^ 2 at h2
  have hr := lt_of_lt_of_le (by positivity : (0:ℝ) < 1/b) h2
  have h4 : 1 / polaronR .d3 U ^ 2 ≤ b :=
    (div_le_iff₀ hr).mpr (by linarith [(div_le_iff₀ hb).mp h2])
  have hhi := hℓ.2.trans (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 2))
  have h5 : ℓ^2 * U * remainder U ≤ b :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hpos.le hhi 2) hU.le) (Real.exp_pos _).le).trans h1.le
  unfold spatialError
  calc
    _ ≤ C * (3*b) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ = ε := by unfold b; field_simp

end FixedU
