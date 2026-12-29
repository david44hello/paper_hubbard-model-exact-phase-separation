-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReadBound
public import ExactHubbard.DisjointPay
public import ExactHubbard.ChainDecay
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- Conditions used to collect reading costs. No terminal record
or occupation is used in choosing these parameters. -/
structure Ready (U b c D : ℝ) : Prop where
  hu : 0 < U
  hb : b ∈ Set.Ioc (0:ℝ) (1/8)
  hc : c ∈ Set.Ioc (0:ℝ) 1
  hd : 0 < D
  hs : 2 ≤ G.scale U 0
  hg : G.growth U
  hm : 20 ≤ G.M
  room : G.k ≠ 0 → G.M+2 ≤ G.mult 1
  decay : ∀ i < G.k, G.noise U b c i ^ 2 * G.scale U (i+1)^d.toNat ≤ 1
  noise : ∀ i ≤ G.k, G.noise U b c i ^ 2 ≤ 3 * Real.exp (-G.scale U i / 6)

def dyad (i : ℕ) := (1/2:ℝ)^(i+1)

def densityCost (U b c D : ℝ) (s : G.Record) (i : ℕ) (a : V d L) :=
  D * G.unitRate U b c i * G.tagWeight U b c i (G.tag s i a)

def volumeCost (U b c D : ℝ) (s : G.Record) :=
  ∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
    G.densityCost U b c D s i a * G.scale U i ^ d.toNat

def siteCost (U b c D : ℝ) (s : G.Record) (x : V d L) :=
  ∑ i : Fin (G.k+1), ∑ a ∈ G.centers i,
    if x ∈ G.support i a then G.densityCost U b c D s i a else 0

def tilt (U b c D : ℝ) (s : G.Record) (x : V d L) :=
  G.siteCost U b c D s x / polaronR d U ^ 2

variable {U b c D : ℝ} {i : ℕ}

lemma dyad_nn (i : ℕ) : 0 ≤ dyad i := by unfold dyad; positivity

lemma dyad_sum (k : ℕ) : ∑ i : Fin (k+1), dyad i ≤ 1 := by
  rw [← Finset.sum_range (f := dyad)]
  have h : ∀ n : ℕ, ∑ i ∈ Finset.range n, dyad i = 1 - (1/2:ℝ)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,dyad,pow_succ]
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

lemma unit_cap (h : G.Ready U b c D) (hi : i ≤ G.k) :
    G.unitRate U b c i ≤ c*dyad i := by
  have hc := h.hc.1
  have hs := G.scale_one (one_le_two.trans h.hs) h.hg hi
  rw [unitRate,div_le_iff₀ (G.positive_scale h.hu i)]
  exact mul_le_mul_of_nonneg_left ((gap_le_one h.hb i).trans hs)
    (show 0 ≤ c*(1/2:ℝ)^(i+1) by positivity)

lemma noisemax (h : G.Ready U b c D) (hi : i ≤ G.k) : G.noise U b c i ^ 2 ≤ 3 := by
  refine (h.noise _ hi).trans ?_
  apply mul_le_of_le_one_right (by norm_num)
  exact Real.exp_le_one_iff.mpr (by linarith only [G.positive_scale h.hu i])

lemma density_nn (h : G.Ready U b c D) (s : G.Record) (i : ℕ) (a : V d L) :
    0 ≤ G.densityCost U b c D s i a := by
  refine mul_nonneg (mul_pos h.hd (G.unit_pos h.hu h.hb.1 h.hc.1 i)).le ?_
  unfold tagWeight; split_ifs <;> positivity

lemma density_max (h : G.Ready U b c D) (s : G.Record) (hi : i ≤ G.k) (a : V d L) :
    G.densityCost U b c D s i a ≤ 4*D*dyad i := by
  have hu := (G.unit_cap h hi).trans (mul_le_of_le_one_left (dyad_nn i) h.hc.2)
  have ht : G.tagWeight U b c i (G.tag s i a) ≤ 4 := by
    unfold tagWeight; split_ifs <;> linarith only [G.noisemax h hi]
  apply (mul_le_mul_of_nonneg_left ht (mul_pos h.hd
    (G.unit_pos h.hu h.hb.1 h.hc.1 i)).le).trans
  linarith only [mul_le_mul_of_nonneg_left hu h.hd.le]

lemma sum_dyad (k : ℕ) {A : ℝ} (ha : 0 ≤ A) :
    ∑ i : Fin (k+1), A*dyad i ≤ A := by
  rw [← Finset.mul_sum]; exact mul_le_of_le_one_right ha (dyad_sum k)

end ExactHubbard.Layout
