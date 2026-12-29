-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Decision
public import ExactHubbard.FineCost
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c C : ℝ} {i : ℕ} {a : V d L} {Z : Interaction d}

def unitRate (U b c : ℝ) (i : ℕ) :=
  c * (1/2:ℝ)^(i+1) * gap b i / G.scale U i

def perBlock (U b c : ℝ) (i : ℕ) (a : V d L) (X : Occupation d L) :=
  G.unitRate U b c i * G.weightVolume U i a X

lemma unit_pos (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (i : ℕ) :
    0 < G.unitRate U b c i :=
  div_pos (mul_pos (by positivity) (prior_gap hb i).1) (G.positive_scale hu i)

lemma per_pos (hu : 0 < U) (hb : 0 < b) (hc : 0 < c)
    (i : ℕ) (a : V d L) (X : Occupation d L) : 0 < G.perBlock U b c i a X :=
  mul_pos (G.unit_pos hu hb hc i)
    ((pow_pos (G.positive_scale hu i) _).trans_le (G.weightVolume_ge U i a X))

lemma base_rate (hu : 0 < U) (hb : 0 < b) (hc : 0 < c)
    (h : 1 ≤ G.scale U 0) (a : V d L) (X : Occupation d L) :
    c*b/16 ≤ G.perBlock U b c 0 a X := by
  have hpow := le_self_pow₀ h (by cases d <;> decide : d.toNat ≠ 0)
  have hh := (mul_le_mul_of_nonneg_left (hpow.trans (G.weightVolume_ge U 0 a X))
    (G.unit_pos hu hb hc 0).le)
  apply le_trans _ hh
  rw [unitRate,div_mul_cancel₀ _ (G.positive_scale hu 0).ne',gap]
  norm_num
  linarith

lemma normalized_rate (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (C : ℝ) (i : ℕ) :
    C / G.scale U 0 ^ 2 / G.scale U i ^ (2*d.toNat) * G.steep U b c i ^ 2 =
      C * G.unitRate U b c i := by
  have h₀ := G.positive_scale hu 0
  have hᵢ := G.positive_scale hu i
  have hg := (prior_gap hb i).1
  have hd : 1 ≤ 2*d.toNat := by cases d <;> decide
  rw [unitRate,steep,Real.sq_sqrt (by positivity),pow_sub₀ _ hᵢ.ne' hd]
  field_simp

lemma coarse_charge (hu : 0 < U) (hb : 0 < b) (hc : 0 < c)
    (hp : G.nodeBound Z U b c C) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (low : Bool) (X : Occupation d L) :
    price Z U (G.testAngle U b c i a low) X ≤
      C * G.perBlock U b c i a X * G.strength U b c i low (G.u U X i a) := by
  apply (hp i hi a ha low X).trans_eq
  dsimp only
  rw [G.normalized_rate hu hb hc]
  change C * G.unitRate U b c i * G.strength U b c i low (G.u U X i a) *
      G.weightVolume U i a X = _
  unfold perBlock
  ring

lemma first_activity (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (U c : ℝ) (i : ℕ) (v : ℝ) :
    G.activity U b c i false v ≤ G.readWeight U b c i .neither v ^ 2 := by
  rw [activity,readWeight_neither]
  split
  · rename_i h
    have ht : (1:ℝ)/4 ≤ v := h.resolve_left (by decide)
    have he : G.angle U b c i true v = Real.pi / 2 := by
      apply G.angle_top hb.1
      change _ ≤ |v|-mid b i/6
      linarith only [(prior_gap hb.1 i).2.2.2,(margin_range hb.1 i).2,hb.2,ht,le_abs_self v]
    rw [he,Real.sin_pi_div_two,mul_one]
  · exact sq_nonneg _

lemma sin_square (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
  linarith only [Real.sin_sq_add_cos_sq x,sq_nonneg (Real.cos x)]

end ExactHubbard.Layout
