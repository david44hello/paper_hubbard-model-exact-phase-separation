-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LeafFits
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c u v δ : ℝ} {i : ℕ}

def activity (U b c : ℝ) (i : ℕ) (low : Bool) (u : ℝ) :=
  if low = true ∨ 1/4 ≤ u then Real.sin (G.angle U b c i low u)^2 else 0

def strength (U b c : ℝ) (i : ℕ) (low : Bool) (u : ℝ) :=
  G.activity U b c i low u + G.noise U b c i ^ 2

lemma strength_nn (U b c : ℝ) (i : ℕ) (low : Bool) (u : ℝ) :
    0 ≤ G.strength U b c i low u := by unfold strength activity; split <;> positivity

lemma full_below (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hu : u ≤ 3/4) :
    G.angle U b c i false u = Real.pi / 2 := by
  apply G.angle_top hb.1
  exact le_max_of_le_left (by linarith only [margin_gap i hb.1,hu,hb.2])

lemma high_plateau (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hu : 3 ≤ u) (low : Bool) :
    G.angle U b c i low u = Real.pi / 2 := by
  apply G.angle_top hb.1
  have h := prior_gap hb.1 i
  cases low
  · exact le_max_of_le_right (by linarith only [margin_gap i hb.1,hu,hb.2])
  · change _ ≤ |u|-mid b i/6
    linarith only [le_abs_self u,h.2.2.2,(margin_range hb.1 i).2,hb.2,hu]

lemma weak_response (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hK : 1 ≤ G.steep U b c i * (gap b i/12))
    (huv : |v-u| ≤ δ) (hd : δ < 1/2) (low : Bool) :
    (G.angle U b c i low v - G.angle U b c i low u)^2 ≤
      32 * G.steep U b c i ^ 2 * δ^2 * Real.exp (2 * (G.steep U b c i * δ)) *
      G.strength U b c i low u := by
  have hw := G.strength_nn U b c i low u
  by_cases ht : low = true ∨ 1/4 ≤ u
  · have h := G.angle_change_of_le low hK huv
    have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow] at hh
    apply hh.trans
    rw [two_mul (G.steep U b c i * δ),Real.exp_add,← sq]
    rw [strength,activity,ite_eq_left ht]
    have hc (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
    apply (mul_le_mul_of_nonneg_left (hc _ _) (sq_nonneg _)).trans_eq
    ring
  · push Not at ht
    have he : low = false := by cases low <;> simp_all
    subst low
    have hv : v ≤ 3/4 := by linarith only [ht.2,hd,(abs_le.mp huv).2]
    have h' : u ≤ 3/4 := by linarith only [ht.2]
    rw [G.full_below hb hv,G.full_below hb h',sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    positivity

theorem response (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hK : 1 ≤ G.steep U b c i * (gap b i/12))
    (huv : |v-u| ≤ δ) (low : Bool) :
    (G.angle U b c i low v - G.angle U b c i low u)^2 ≤
      32 * G.steep U b c i ^ 2 * δ^2 *
        Real.exp (2 * min (G.steep U b c i * δ) (G.steep U b c i * gap b i)) *
        G.strength U b c i low u := by
  have h := prior_gap hb.1 i
  have hg : gap b i < 1/2 := by
    linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2,(margin_range hb.1 i).2,hb.2]
  have ht : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  rcases le_total δ (gap b i) with he|he
  · rw [min_eq_left (mul_le_mul_of_nonneg_left he ht)]
    exact G.weak_response hb hK huv (he.trans_lt hg) low
  rw [min_eq_right (mul_le_mul_of_nonneg_left he ht)]
  have hu := G.angle_range hb.1 U c i low u
  have hv := G.angle_range hb.1 U c i low v
  have h₁ : |G.angle U b c i low v - G.angle U b c i low u| ≤ Real.pi/2 :=
    abs_le.mpr ⟨by linarith only [hu.2,hv.1],by linarith only [hv.2,hu.1]⟩
  have h₂ : Real.pi/2 ≤ Real.exp (G.steep U b c i * gap b i) * G.noise U b c i := by
    rw [noise,mul_left_comm,← Real.exp_add]
    apply le_mul_of_one_le_right (by positivity)
    apply Real.one_le_exp
    linarith only [hK]
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans h₂) 2
  rw [sq_abs,mul_pow] at h₃
  have ht' : 1 ≤ G.steep U b c i * δ := by
    linarith only [hK,mul_le_mul_of_nonneg_left he ht]
  have h₄ : 1 ≤ 32 * G.steep U b c i ^ 2 * δ^2 := by
    rw [mul_assoc,← mul_pow]; linarith only [one_le_pow₀ ht' (n := 2)]
  apply h₃.trans
  rw [two_mul (G.steep U b c i * gap b i),Real.exp_add,← sq]
  apply mul_le_mul (le_mul_of_one_le_left (sq_nonneg _) h₄) _ (sq_nonneg _) (by positivity)
  apply le_add_of_nonneg_left
  unfold activity; split <;> positivity

end ExactHubbard.Layout
