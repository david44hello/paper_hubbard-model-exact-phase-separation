-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripPrice
public import ExactHubbard.ChainParameters
public import ExactHubbard.LowLineProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L q : ℕ} [NeZero L] {U B C₀ ε μ p a₀ η : ℝ}
    {P : Law (Draw d q)} {O : Region d L} {Z : Interaction d}

lemma overall_pos (d : Dim) (hb : 1 ≤ B) (hc : 0 < C₀) : 0 < overall d B C₀ := by
  have h₁ := remove_nn d hb hc.le
  have h₂ := cut_nn d hc.le
  have h₃ := K_nn d hb
  unfold overall
  positivity

theorem low_bound (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (hB : 1 ≤ B) (hs : 10 ≤ width d U q) (hd : q ∣ L)
    (hP : ProductLaw (d := d) P B) (ho : UnionGrid (d := d) q O)
    {φ : Ensemble d L} (hη : η ∈ Set.Icc (0:ℝ) 1)
    (hφ : φ.energy Z U a₀ μ Finset.univ 0 ≤ (-p+η) * volume d U L)
    (f : Ensemble d L) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) :
    LowBound Z U a₀ ε μ p (overall d B C₀) q O P κ f φ η := by
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hb := h.positive.le
  have he := h.small.1
  have hp := polaronR_pos d h.pos
  have hw : 0 < width d U q := by linarith only [hs]
  have hC := remove_nn d hB hb
  have hD := cut_nn d hb
  have hK := K_nn d hB
  have hρ := density_nn h.pos φ
  have h₁ := mul_le_mul_of_nonneg_left (avg_count h.radius hB hs hq hd hP ho f) hC
  have hm : 0 ≤ Strip.removeCost d B C₀ * (vacancyDensity U φ + 2 / polaronR d U) + 4 * ε :=
    by positivity
  have h₂ := mul_le_mul_of_nonneg_left (avg_volume h.pos h.radius hB hs hq hd hP ho) hm
  have h₃ := mul_le_mul_of_nonneg_left (avg_border h.pos hB hq hd hP ho)
    (show 0 ≤ 3 * cutConst d C₀ by positivity)
  have h₄ := mul_le_mul_of_nonneg_right
    (coeff hC hD hK hρ he (show 0 ≤ 1 / polaronR d U by positivity)) (area_nn h.pos q O)
  have hb' : Strip.removeCost d B C₀ * K d B ≤ overall d B C₀ := by
    unfold overall
    linarith only [mul_nonneg hC hK,mul_nonneg hD hK,hK]
  have h₅ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb' hw.le)
    (Leaf.defects_nonneg f q O)
  have ha := P.mean_le (fun t _ => point_cost h hl hB hη hφ f κ hk (shift (d := d) O t))
  simp only [Law.mean_add,Law.mean_scale,Law.mean_const] at ha
  rw [mul_div_assoc] at h₅
  rw [show 2 / polaronR d U = 2*(1/polaronR d U) by ring] at h₂ ha
  unfold shiftedZone radius at h₁ h₂
  unfold LowBound
  dsimp only
  unfold area width at h₂ h₃ h₄
  unfold width at h₁ h₅
  unfold vacancyDensity at h₂ h₄ ha
  unfold overall at h₅ ⊢
  linarith only [ha,h₁,h₂,h₃,h₄,h₅]

theorem low (d : Dim) : LowLaw d := by
  intro C₀ B hc hb
  refine ⟨overall d B C₀,overall_pos d hb hc,?_⟩
  filter_upwards [eventually_ge_atTop (24:ℝ),eventually_ge_atTop (4*Remove.allowance d C₀),
    (Layout.radii d).eventually_ge_atTop 1] with U hu hcost hr
  intro ε he Z hZ a₀ _ q hq
  filter_upwards [hZ.2.2] with L hL
  intro inst heven hd O ho P hP μ hm p hl κ hk f φ η hη hφ
  exact low_bound ⟨hL heven,hu,hcost,hr,hc,he,hm,(by decide : 3 ≤ 4).trans heven.1⟩
    hl hb hq hd hP ho hη hφ f κ hk

end ExactHubbard.Join

namespace ExactHubbard

theorem proposition_6_1_proved : proposition_6_1 := Join.low

theorem corollary_6_2_proved : corollary_6_2 :=
  corollary_6_2_of_low proposition_6_1_proved

end ExactHubbard
