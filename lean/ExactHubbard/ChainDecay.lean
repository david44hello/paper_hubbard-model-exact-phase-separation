-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.AngleRate
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout
variable {d : Dim}

/-- The exponential error absorbs any fixed polynomial in the side length. -/
lemma exp_mul_pow_small (C : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, C * Real.exp (-x / 6) * x^n ≤ δ := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (n : ℝ) (1/6) (by norm_num)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with x hx
  change C * (x ^ (n : ℝ) * Real.exp (-(1/6) * x)) < δ at hx
  rw [Real.rpow_natCast, show -(1/6:ℝ) * x = -x / 6 by ring] at hx
  rw [mul_assoc, mul_comm (Real.exp _) (x^n)]
  exact hx.le

/-- One extra power of the side length gives a dyadic bound at every
level, with a single threshold independent of the level. -/
lemma exp_mul_pow_dyadic {C : ℝ} (hC : 0 < C) (n : ℕ) :
    ∀ᶠ S : ℝ in atTop, ∀ i : ℕ, ∀ x ≥ (16:ℝ)^i * S,
      C * Real.exp (-x / 6) * x^n ≤ (1/2:ℝ)^(i+1) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (exp_mul_pow_small C (n+1) zero_lt_one)
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop T] with S hS hs
  intro i x hx
  have hS₀ : 0 ≤ S := by linarith only [hS]
  have hSx : S ≤ x := by
    refine le_trans ?_ hx
    exact le_mul_of_one_le_left hS₀ (one_le_pow₀ (by norm_num))
  have hx₀ := hS₀.trans hSx
  have hp : (2:ℝ)^i ≤ 16^i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have h₂ : (2:ℝ)^(i+1) ≤ x := by
    rw [pow_succ]
    exact (mul_le_mul hp hS (by norm_num) (by positivity)).trans hx
  rw [one_div_pow, le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * Real.exp (-x / 6) * x^n * x :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = C * Real.exp (-x / 6) * x^(n+1) := by rw [pow_succ, mul_assoc]
    _ ≤ 1 := hT x (hs.trans hSx)

/-- The error in Proposition 5.3 below the last level. The upper growth
bound costs `100*M` powers of the current scale, and the geometric
lower bound supplies the remaining power in the decay estimate. -/
theorem chain_decay {C : ℝ} (hC : 0 < C) (M : ℕ) :
    ∀ᶠ S : ℝ in atTop, ∀ (U : ℝ) (L : ℕ) [NeZero L] (G : Layout d L),
      S ≤ G.scale U 0 → G.growth U → ∀ i < G.k,
        C * Real.exp (-G.scale U i / 6) * G.scale U (i+1)^M ≤
          (1/2:ℝ)^(i+1) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),
    exp_mul_pow_dyadic hC (100*M)] with S hS hdec
  intro U L _ G hs hg i hi
  have hs₂ := hS.trans hs
  have hs₀ : 0 ≤ G.scale U 0 := by linarith only [hs₂]
  have hlow : (16:ℝ)^i * S ≤ G.scale U i :=
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (16:ℝ)^i)).trans
      (G.scale_geometric hs₂ hg hi.le)
  have hnext : 0 ≤ G.scale U (i+1) :=
    (pow_nonneg hs₀ _).trans (G.scale_ge_pow hs₀ hg (Nat.succ_le_of_lt hi))
  calc
    _ ≤ C * Real.exp (-G.scale U i / 6) * (G.scale U i ^ 100)^M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnext (hg i hi).2 M) (by positivity)
    _ = C * Real.exp (-G.scale U i / 6) * G.scale U i ^ (100*M) := by
      rw [pow_mul (G.scale U i) 100 M]
    _ ≤ _ := hdec i _ hlow

/-- The last-level error decays faster than every polynomial, uniformly
over all side lengths permitted by the lower growth bound. -/
theorem fast_exp {C s : ℝ} (hC : 0 < C) (hs : 2 ≤ s) :
    Fast s (fun _ ℓ => C * Real.exp (-ℓ / 6)) := by
  constructor
  · intro i ℓ _
    exact mul_nonneg hC.le (Real.exp_pos _).le
  intro n δ hδ
  obtain ⟨T,hT⟩ := eventually_atTop.mp (exp_mul_pow_small C n hδ)
  have hs₁ : 1 < s := by linarith only [hs]
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hs₁).eventually_ge_atTop T]
    with i hi
  intro ℓ hℓ
  have hi' : i ≤ (10:ℕ)^i :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 10) i)
  exact hT ℓ (hi.trans ((pow_le_pow_right₀ hs₁.le hi').trans hℓ))

end Layout

end ExactHubbard
