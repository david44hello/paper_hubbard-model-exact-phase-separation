-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarLoss
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb CellSurface FixedU.Marginal Coherent.PlanarCost
open WeakExchange.Exterior (root)
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable {U b c S ρ w δ τ η R a : ℝ}

lemma planar_trace_small {δ₁ δ₂ C₂ : ℝ} (hd : 0 < δ₁) (hd' : 0 < δ₂) (hC : 0 < C₂)
    (hw : 0 < w) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ (l l₁ q s : ℕ), PlanarCost.Fits R l → PlanarCost.Fits R l₁ →
    R ^ (1-(1:ℝ)/10/2) ≤ (s:ℝ) → (s:ℝ) ≤ R → (q:ℝ)/R ≤ S →
    traceRate l l₁ R τ C₂ ≤ rhoStarConst .d2 * δ₁ ∧
    PlanarCost.lossCoeff w η * (traceRate l l₁ R τ C₂ * ((q:ℝ)/R)^2) ≤ δ₂ := by
  let r := fun R : ℝ => R ^ (-((1:ℝ)/20))
  let c := partLossConst / τ^2
  let x := fun R => c * (r R)^2 * C₂
  let a := PlanarCost.lossCoeff w η
  have hr : Tendsto r atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)
  have hx : Tendsto x atTop (𝓝 0) := by simpa using ((hr.pow 2).const_mul c).mul_const C₂
  have hy : Tendsto (fun R => a*(x R*S^2)) atTop (𝓝 0) := by
    simpa using (hx.mul_const (S^2)).const_mul a
  have hc : 0 ≤ c := div_nonneg partLossConst_pos.le (sq_nonneg _)
  have ha : 0 ≤ a := mul_nonneg (by positivity)
    (zero_le_one.trans (Outside.one_le_cellBadConst .d2 hw.le (by positivity)))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    hx.eventually (gt_mem_nhds (mul_pos (Sec1.rhoStarConst_pos .d2) hd)),
    hy.eventually (gt_mem_nhds hd')] with R hR hxR hyR
  intro l l₁ q s hl hl₁ hs hs' hq
  have h0 := zero_lt_one.trans_le hR
  have one (j : ℕ) (hj : PlanarCost.Fits R j) : lossRate j R τ * C₂ ≤ x R := by
    have h := (fits_bounds hR hj hs hs').2.2.2.2.1
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h 2) hc) hC.le
  have htr : traceRate l l₁ R τ C₂ ≤ x R := by
    unfold traceRate
    linarith only [one l hl,one l₁ hl₁]
  refine ⟨htr.trans hxR.le,le_trans ?_ hyR.le⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul htr (pow_le_pow_left₀ (by positivity) hq 2)
    (sq_nonneg _) (by unfold x; positivity)) ha

lemma planar_stop {q : ℕ} (hR : 0 < R) (hq : R ≤ (q:ℝ)) (W : Window)
    (hd : 0 < δ) (hs : (W.stop:ℝ)/R ≤ 1/(728^3/(δ/100)^2+728)) :
    (728 ^ 3 / (δ / 100) ^ 2 + 728) * ((W.stop : ℝ) / (q : ℝ)) ≤ 1 :=
  (le_div_iff₀' (by positivity : 0 < 728^3/(δ/100)^2+728)).mp
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) hR hq).trans hs)

end ExactHubbard.Layout
