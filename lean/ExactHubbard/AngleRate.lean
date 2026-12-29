-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Tree
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout
variable {d : Dim}

section
variable {L : ℕ} [NeZero L] (G : Layout d L)

/-- The first inequality of (super), with level one indexed by zero. -/
lemma scale_ge_pow {U : ℝ} (hs : 0 ≤ G.scale U 0) (hg : G.growth U)
    {i : ℕ} (hi : i ≤ G.k) :
    G.scale U 0 ^ (10^i : ℕ) ≤ G.scale U i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ (10:ℕ) i, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hs _) (ih (Nat.le_of_succ_le hi)) 10).trans
      (hg i hi).1

/-- Each step supplies the factor sixteen needed to compensate for
the four dyadic factors in the squared steepness estimate. -/
lemma scale_geometric {U : ℝ} (hs : 2 ≤ G.scale U 0) (hg : G.growth U)
    {i : ℕ} (hi : i ≤ G.k) :
    (16:ℝ)^i * G.scale U 0 ≤ G.scale U i := by
  have hs₀ : 0 ≤ G.scale U 0 := by linarith only [hs]
  induction i with
  | zero => simp
  | succ i ih =>
    have hprev := ih (Nat.le_of_succ_le hi)
    have hx : 2 ≤ G.scale U i := by
      refine hs.trans (le_trans ?_ hprev)
      exact le_mul_of_one_le_left hs₀ (one_le_pow₀ (by norm_num))
    have hx₀ : 0 ≤ G.scale U i := by linarith only [hx]
    have h₉ : 16 ≤ G.scale U i ^ 9 :=
      (by norm_num : (16:ℝ) ≤ 2^9).trans (pow_le_pow_left₀ (by norm_num) hx 9)
    rw [pow_succ' (16:ℝ) i, mul_assoc]
    calc
      _ ≤ G.scale U i ^ 9 * G.scale U i :=
        mul_le_mul h₉ hprev (by positivity) (pow_nonneg hx₀ _)
      _ = G.scale U i ^ 10 := (pow_succ _ 9).symm
      _ ≤ _ := (hg i hi).1

end

private lemma gap_cube_mul (b : ℝ) (i : ℕ) :
    (1/2:ℝ)^(i+1) * gap b i ^ 3 * 16^i = b^3/1024 := by
  have h : ((1/2:ℝ)^i)^4 * 16^i = 1 := by
    rw [← pow_mul, Nat.mul_comm i 4, pow_mul, ← mul_pow,
      show (1/2:ℝ)^4 * 16 = 1 by norm_num, one_pow]
  rw [gap, pow_add (1/2:ℝ) i 1, pow_add (1/2:ℝ) i 3]
  calc
    _ = b^3/1024 * (((1/2:ℝ)^i)^4 * 16^i) := by ring
    _ = _ := by rw [h, mul_one]

/-- A uniform strengthened form of the steepness inequality in (super).
The threshold for the base scale depends only on b and c. -/
theorem steep_large {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ (U : ℝ) (L : ℕ) [NeZero L] (G : Layout d L),
      S ≤ G.scale U 0 → G.growth U → ∀ i ≤ G.k,
        12 * G.scale U i ≤ G.steep U b c i * gap b i := by
  have ha : 0 < c * (b^3/1024) := by positivity
  filter_upwards [eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (144 / (c * (b^3/1024)))] with S hS hA
  intro U L _ G hs hg i hi
  have hs₂ := hS.trans hs
  have hs₁ : 1 ≤ G.scale U 0 := by linarith only [hs₂]
  have hs₀ := zero_le_one.trans hs₁
  have hx : 1 ≤ G.scale U i :=
    (one_le_pow₀ hs₁).trans (G.scale_ge_pow hs₀ hg hi)
  have hx₀ := zero_le_one.trans hx
  have hgap : 0 < gap b i := by unfold gap; positivity
  have ht : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  have hbase : 144 ≤ G.scale U 0 ^ 3 * (c * (b^3/1024)) := by
    apply (div_le_iff₀ ha).mp
    exact (hA.trans hs).trans (le_self_pow₀ hs₁ (by decide : (3:ℕ) ≠ 0))
  have hd : 3 ≤ 2*d.toNat-1 := by cases d <;> decide
  have hp : G.scale U i ^ 2 * ((16:ℝ)^i * G.scale U 0) ≤
      G.scale U i ^ (2*d.toNat-1) := by
    calc
      _ ≤ G.scale U i ^ 2 * G.scale U i :=
        mul_le_mul_of_nonneg_left (G.scale_geometric hs₂ hg hi) (sq_nonneg _)
      _ = G.scale U i ^ 3 := (pow_succ _ 2).symm
      _ ≤ _ := pow_le_pow_right₀ hx hd
  refine le_of_sq_le_sq ?_ (mul_nonneg ht hgap.le)
  rw [mul_pow (G.steep U b c i), steep, Real.sq_sqrt (by positivity)]
  calc
    (12 * G.scale U i)^2 = 144 * G.scale U i ^ 2 := by ring
    _ ≤ G.scale U 0 ^ 3 * (c * (b^3/1024)) * G.scale U i ^ 2 :=
      mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
    _ = c * (1/2:ℝ)^(i+1) * gap b i *
        (G.scale U i ^ 2 * (16^i * G.scale U 0)) *
        G.scale U 0 ^ 2 * gap b i ^ 2 := by
      rw [← gap_cube_mul b i]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hp (by positivity)

/-- The middle inequality of (super). -/
theorem scale_le_steep {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ (U : ℝ) (L : ℕ) [NeZero L] (G : Layout d L),
      S ≤ G.scale U 0 → G.growth U → ∀ i ≤ G.k,
        G.scale U i ≤ G.steep U b c i * gap b i := by
  filter_upwards [steep_large (d := d) hb hc] with S hS
  intro U L _ G hs hg i hi
  have ht : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  have hgap : 0 < gap b i := by unfold gap; positivity
  linarith only [hS U L G hs hg i hi, mul_nonneg ht hgap.le]

lemma noise_sq_le_of_steep {L : ℕ} [NeZero L] (G : Layout d L)
    {U b c : ℝ} {i : ℕ} (h : G.scale U i ≤ G.steep U b c i * gap b i) :
    G.noise U b c i ^ 2 ≤ 3 * Real.exp (-G.scale U i / 6) := by
  have hπ : (Real.pi/2)^2 ≤ 3 := by
    calc
      _ ≤ (3.15/2:ℝ)^2 :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right Real.pi_lt_d2.le (by norm_num)) 2
      _ ≤ 3 := by norm_num
  rw [noise, mul_pow]
  refine mul_le_mul hπ ?_ (sq_nonneg _) (by norm_num)
  rw [sq, ← Real.exp_add, Real.exp_le_exp]
  linarith only [h]

/-- The exponential noise bound in (super), uniformly over all levels. -/
theorem noise_sq_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ S : ℝ in atTop, ∀ (U : ℝ) (L : ℕ) [NeZero L] (G : Layout d L),
      S ≤ G.scale U 0 → G.growth U → ∀ i ≤ G.k,
        G.noise U b c i ^ 2 ≤ 3 * Real.exp (-G.scale U i / 6) := by
  filter_upwards [scale_le_steep (d := d) hb hc] with S hS
  intro U L _ G hs hg i hi
  exact G.noise_sq_le_of_steep (hS U L G hs hg i hi)

end Layout

end ExactHubbard
