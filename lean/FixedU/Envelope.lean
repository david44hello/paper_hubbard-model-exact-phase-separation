-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Model
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

/-- Eventual two-sided barriers force the limsup into the limiting interval.
Both bounds on the sequence are established before using the real limsup. -/
theorem envelope_bound (a f g : ℕ → ℝ) (b y : ℝ)
    (hg : Tendsto g atTop (𝓝 b)) (hf : Tendsto f atTop (𝓝 y))
    (h : ∀ᶠ n : ℕ in atTop, |a n - f n| ≤ g n) :
    |limsup a atTop - y| ≤ b := by
  have hlo : ∀ᶠ n in atTop, (f - g) n ≤ a n := by
    filter_upwards [h] with n hn
    simp only [Pi.sub_apply]
    linarith [(abs_le.mp hn).1]
  have hhi : ∀ᶠ n in atTop, a n ≤ (f + g) n := by
    filter_upwards [h] with n hn
    simp only [Pi.add_apply]
    linarith [(abs_le.mp hn).2]
  have hL : Tendsto (f - g) atTop (𝓝 (y - b)) := hf.sub hg
  have hH : Tendsto (f + g) atTop (𝓝 (y + b)) := hf.add hg
  have lb : IsBoundedUnder (· ≥ ·) atTop a := by
    obtain ⟨c, hc⟩ := hL.isBoundedUnder_ge
    exact ⟨c, show ∀ᶠ n in atTop, c ≤ a n from
      (eventually_map.mp hc).and hlo |>.mono (fun _ hh => hh.1.trans hh.2)⟩
  have ub : IsBoundedUnder (· ≤ ·) atTop a := by
    obtain ⟨c, hc⟩ := hH.isBoundedUnder_le
    exact ⟨c, show ∀ᶠ n in atTop, a n ≤ c from
      (hhi.and (eventually_map.mp hc)).mono (fun _ hh => hh.1.trans hh.2)⟩
  have low := limsup_le_limsup hlo hL.isBoundedUnder_ge.isCoboundedUnder_le ub
  have high := limsup_le_limsup hhi lb.isCoboundedUnder_le hH.isBoundedUnder_le
  rw [hL.limsup_eq] at low
  rw [hH.limsup_eq] at high
  rw [abs_le]
  constructor <;> linarith

theorem limit_identification {d : Dim} {U : ℝ} {e : ℝ → ℝ}
    (h : HasLimit d (hubExcess d U) e) (δ : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    hubEnergy d U δ = e δ :=
  (h δ hδ side (rounded d δ) (fun n => ⟨side_size n, rounded_le d hδ n⟩)
    side_top (density_rounded d hδ.1)).limsup_eq

/-- No slope approximates both of the two indicated densities. -/
theorem slope_obstruction {c r g : ℝ} (hr : 0 < r) (hc : r < c) (hg : 0 < g) :
    ∃ ε b : ℝ, 0 < ε ∧ 0 < b ∧
    ∀ (J s K m x y : ℝ), 0 < J →
    x ≤ (K + ε) * r * J → (K * c + g - ε * c) * J ≤ y →
    b * J ≤ |x - m * (r * s)| ∨ b * J ≤ |y - m * (c * s)| := by
  have hc0 := hr.trans hc
  let ε := g / (4*c)
  let b := r*g / (4*(c+r))
  have he : 0 < ε := by unfold ε; positivity
  have hb : 0 < b := by unfold b; positivity
  have h1 : ε * (4*c) = g := div_mul_cancel₀ _ (by positivity)
  have h2 : b * (4*(c+r)) = r*g := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,b,he,hb,?_⟩
  intro J s K m x y hj hx hy
  by_contra! hf
  have hx' : m * (r*s) < (K + ε) * r * J + b * J := by linarith [(abs_lt.mp hf.1).1]
  have hy' : (K*c + g - ε*c)*J < m * (c*s) + b * J := by linarith [(abs_lt.mp hf.2).2]
  linarith only [mul_lt_mul_of_pos_left hx' hc0, mul_lt_mul_of_pos_left hy' hr,
    congrArg (fun z => z * r * J) h1, congrArg (fun z => z * J) h2,
    show 0 < r*g*J by positivity]

end FixedU
