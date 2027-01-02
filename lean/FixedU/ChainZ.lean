-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PlanCharge
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface

variable {d : Dim} {J b c ε C₀ : ℝ} {q M : ℕ} {Z : Perturbation d}

lemma small_for_large (d : Dim) (S C₀ ε : ℝ) (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ J : ℝ, 0 < J → R₀ ≤ polaronR d (4/J) →
    ∀ q : ℕ, 2 ≤ width d J q → width d J q ≤ S →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε → Budget.Small d J C₀ ε q Z.range := by
  let a := Budget.factor d C₀ ε
  let b := slopeFactor d * rhoStarConst d ^ 2
  have hb : 0 < b := mul_pos (slopeFactor_pos d) (pow_pos (Sec1.rhoStarConst_pos d) _)
  have hocc : 0 < occFactor d := by
    have hd : 0 < d.toNat := by have := HubbardCoexistence.Phys.dim_two_le d; omega
    unfold occFactor; positivity
  have hn : 0 ≤ a := by unfold a Budget.factor momentFactor shortFactor; positivity
  refine ⟨max 1 (max (a/b) (a*64^2*S^d.toNat / occFactor d)),le_max_left _ _,?_⟩
  intro J hj hr q hs hs' Z hz
  let R := polaronR d (4/J)
  have hR : 1 ≤ R := (le_max_left _ _).trans hr
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hsq : R ≤ R^2 := by nlinarith
  have h1 := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have h2 := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  constructor
  · rw [mul_comm (slopeFactor d * rhoStarConst d ^ 2)]
    exact (div_le_iff₀ hb).mp (h1.trans hsq)
  · have ht := (div_le_iff₀ hocc).mp (h2.trans hsq)
    rw [mul_comm (R^2)] at ht
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ width d J q) hs' _)
      (mul_nonneg hn (by norm_num))).trans ht
  · have hS : 2 * R ≤ q := (le_div_iff₀ hR').mp hs
    have hlen : (Z.range:ℝ) ≤ R := hz.1.trans (Real.sqrt_le_iff.mpr ⟨hR'.le,hsq⟩)
    exact_mod_cast (show 2 * (Z.range:ℝ) ≤ q by linarith)

lemma twice_error (d : Dim) (J b : ℝ) (q : ℕ) :
    Tendsto (fun k => 2*readError d J b q k / levelGap b k) atTop (𝓝 0) ∧
    Tendsto (fun k => 2*readError d J b q k * width d J (topSide q k) / levelGap b k)
      atTop (𝓝 0) := by
  constructor
  · simpa only [mul_zero,mul_div_assoc] using (error_per_gap d J b q).const_mul 2
  · simpa only [mul_zero,mul_assoc,mul_div_assoc] using (error_length_per_gap d J b q).const_mul 2

/-- Proposition 3.5, with base scale chosen before the exchange and
perturbation. The side is s times four to the level index. The error in
scaled volume units is Scale.rate (blockFactor d) s (b/8), independent of
both J and Z. -/
theorem chainZ (d : Dim) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    (hb : 0 < b) (hb' : b < 1/8) (hm : 1 ≤ M) (hp : 0 < c) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ S : ℝ, s₀ ≤ S →
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ J : ℝ, 0 < J → R₀ ≤ polaronR d (4/J) →
    ∀ q : ℕ, width d J q ∈ Set.Icc s₀ S →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε → ∀ m : ℝ,
      PlanCharge Z J b m (readPayment d J c q) q M (fun k => 2*readError d J b q k) := by
  obtain ⟨s,hs,h⟩ := smallCharges_threshold d b hb M (half_pos hp)
  refine ⟨s,hs,?_⟩
  intro S _
  obtain ⟨R,hR,hlarge⟩ := small_for_large d S C₀ ε hc he
  refine ⟨R,hR,?_⟩
  intro J hj hr q hq Z hz m
  have hs' := h _ hq.1
  have hsm := hlarge J hj hr q (by linarith [hs'.1]) hq.2 Z hz
  have hch := Budget.plan_charge hz hc he hj (hR.trans hr) hb hb'.le hs' hm hsm m
  rwa [show 2 * readPayment d J (c/2) q = readPayment d J c q by unfold readPayment;ring] at hch

/-- The remaining leaf estimate. Thresholds are uniform over the indicated
compact range of base scales, all depths and all admissible potentials. -/
def LeafLawZ (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ b₀ < 1/8 ∧ 0 < c ∧
    ∀ b : ℝ, 0 < b → b ≤ b₀ →
    ∃ (M : ℕ) (s₀ δ : ℝ), 3 ≤ M ∧ 1 ≤ s₀ ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ S : ℝ, s₀ ≤ S → ∃ ε R₀ : ℝ, 0 < ε ∧ 1 ≤ R₀ ∧
    ∀ J : ℝ, 0 < J → R₀ ≤ polaronR d (4/J) →
    ∀ q : ℕ, 0 < q → CorrectPeriod (polaronR d (4/J)) δ q →
      width d J q ∈ Set.Icc s₀ S →
    ∀ Z : Perturbation d, Z.Admissible J C₀ ε →
    ∀ e : ℝ → ℝ, HasLimit d (Z.excess J) e → ConvexOn ℝ (Set.Icc 0 1) e →
    ∀ m : ℝ, Supports e (cutoff d J (8*b)) m →
      PlanFloor Z J b m (pressure e (cutoff d J (8*b)) m) (gain d J b c q) q M

end FixedU
