-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RampChange
public import ExactHubbard.Windows
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c v : ℝ} {i : ℕ}

def excursion (b : ℝ) (i : ℕ) (low : Bool) (v : ℝ) :=
  if low then |v| - mid b i / 6 else max (1 - mid b i - v) (v - 2 - mid b i)

lemma as_ramp (U b c : ℝ) (i : ℕ) (low : Bool) (v : ℝ) :
    G.angle U b c i low v =
      ramp (G.steep U b c i) (gap b i / 12) (excursion b i low v) := by
  simp only [angle,noise,ramp,excursion,mul_div_assoc]
  rfl

lemma angle_range (hb : 0 < b) (U c : ℝ) (i : ℕ) (low : Bool) (v : ℝ) :
    G.angle U b c i low v ∈ Set.Icc 0 (Real.pi/2) := by
  rw [G.as_ramp]
  exact ramp_mem_Icc (by unfold gap; positivity) (Real.sqrt_nonneg _) _

lemma angle_zero (hb : 0 < b) {low : Bool} (h : excursion b i low v ≤ 0) :
    G.angle U b c i low v = 0 := by
  have hp : 0 < gap b i / 12 := by unfold gap; positivity
  rw [G.as_ramp]
  simp only [ramp,ite_eq_left (h.trans hp.le),max_eq_left h,zero_div,mul_zero]

lemma angle_top (hb : 0 < b) {low : Bool} (h : gap b i/6 ≤ excursion b i low v) :
    G.angle U b c i low v = Real.pi/2 := by
  have hg : 0 < gap b i := by unfold gap; positivity
  have hk : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  rw [G.as_ramp]
  simp only [ramp,ite_eq_right (show ¬excursion b i low v ≤ gap b i/12 by linarith)]
  apply min_eq_left
  rw [mul_assoc,← Real.exp_add]
  apply le_mul_of_one_le_right (by positivity)
  apply Real.one_le_exp
  linarith only [mul_le_mul_of_nonneg_left h hk]

lemma plateau_low (hb : 0 < b) (h : Real.sin (G.angle U b c i true v) ≠ 0) :
    mid b i / 6 < |v| := by
  by_contra! hh
  exact h ((congrArg Real.sin (G.angle_zero hb
    (show excursion b i true v ≤ 0 from sub_nonpos.mpr hh))).trans Real.sin_zero)

lemma plateau_full (hb : 0 < b) (h : Real.sin (G.angle U b c i false v) ≠ 0) :
    v < 1-mid b i ∨ 2+mid b i < v := by
  by_contra! hh
  apply h
  rw [G.angle_zero hb,Real.sin_zero]
  exact max_le (by linarith [hh.1]) (by linarith [hh.2])

lemma allowed_low (hb : 0 < b) (h : Real.cos (G.angle U b c i true v) ≠ 0) :
    |v| ≤ margin b i / 6 := by
  by_contra! hh
  apply h
  rw [G.angle_top hb,Real.cos_pi_div_two]
  change _ ≤ |v| - mid b i / 6
  linarith only [hh,(prior_gap hb i).2.2.2]

lemma allowed_full (hb : 0 < b) (h : Real.cos (G.angle U b c i false v) ≠ 0) :
    1-margin b i ≤ v ∧ v ≤ 2+margin b i := by
  have ht : excursion b i false v < gap b i / 6 := by
    by_contra! h'
    exact h ((congrArg Real.cos (G.angle_top hb h')).trans Real.cos_pi_div_two)
  have hh := max_lt_iff.mp (show max (1-mid b i-v) (v-2-mid b i) < gap b i/6 from ht)
  have hg := prior_gap hb i
  constructor <;> linarith only [hh.1,hh.2,hg.1,hg.2.2.2]

lemma neither_range (hb : 0 < b)
    (h : Real.sin (G.angle U b c i false v) * Real.sin (G.angle U b c i true v) ≠ 0) :
    v ∈ Set.Icc (mid b i / 6) (1-mid b i) ∨ 2+mid b i ≤ v ∨ v ≤ -(mid b i/6) := by
  have he := G.plateau_low hb (right_ne_zero_of_mul h)
  rcases G.plateau_full hb (left_ne_zero_of_mul h) with hh|hh
  · rcases lt_or_ge v 0 with h'|h'
    · rw [abs_of_neg h'] at he
      exact .inr (.inr (by linarith))
    · rw [abs_of_nonneg h'] at he
      exact .inl ⟨he.le,hh.le⟩
  · exact .inr (.inl hh.le)

end ExactHubbard.Layout
