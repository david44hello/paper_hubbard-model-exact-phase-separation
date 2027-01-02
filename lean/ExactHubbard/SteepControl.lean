-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Response
public import ExactHubbard.AngleRate
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c : ℝ} {i : ℕ}

lemma scale_identity (hu : 0 < U) (i : ℕ) : G.scale U i * polaronR d U = G.sideAt i :=
  div_mul_cancel₀ _ (HubbardSurface.polaronR_pos d hu).ne'

lemma q_eq (hu : 0 < U) : (G.q:ℝ) = G.scale U 0 * polaronR d U := by
  simp [scale,sideAt,G.base,div_mul_cancel₀ _ (HubbardSurface.polaronR_pos d hu).ne']

lemma scale_one (hs : 1 ≤ G.scale U 0) (hg : G.growth U) (hi : i ≤ G.k) :
    1 ≤ G.scale U i :=
  (one_le_pow₀ hs).trans (G.scale_ge_pow (zero_le_one.trans hs) hg hi)

lemma gap_le_one (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (i : ℕ) : gap b i ≤ 1 := by
  have h := prior_gap hb.1 i
  linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2,(margin_range hb.1 i).2,hb.2]

lemma steep_normal (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (i : ℕ) :
    G.steep U b c i * Real.sqrt (G.scale U i) ≤ G.scale U 0 * G.scale U i ^ d.toNat := by
  have h₀ := G.positive_scale hu 0
  have hᵢ := G.positive_scale hu i
  have hgap := (prior_gap hb.1 i).1
  have hcp := hc.1
  have ha : c * (1/2:ℝ)^(i+1) * gap b i ≤ 1 :=
    ((mul_le_of_le_one_right (by positivity) (gap_le_one hb i)).trans
      (mul_le_of_le_one_right hc.1.le (pow_le_one₀ (by norm_num) (by norm_num)))).trans hc.2
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,steep,Real.sq_sqrt (by positivity),Real.sq_sqrt hᵢ.le]
  calc
    _ ≤ 1 * G.scale U i ^ (2*d.toNat-1) * G.scale U 0^2 * G.scale U i := by
      gcongr
    _ = _ := by
      rw [one_mul,mul_right_comm,← pow_succ,
        Nat.sub_add_cancel (by cases d <;> decide : 1 ≤ 2*d.toNat),
        Nat.mul_comm 2 d.toNat,pow_mul,mul_pow,mul_comm]

def motion (d : Dim) := 32 / rhoStarConst d

lemma motion_pos (d : Dim) : 0 < motion d :=
  div_pos (by norm_num) (Sec1.rhoStarConst_pos d)

def packet (U : ℝ) (i : ℕ) (s : ℝ) :=
  32 * s * min 1 (s/G.q) / (rhoStarConst d * G.scale U i ^ d.toNat)

lemma packet_bound (hu : 0 < U) (i : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    G.packet U i s ≤ motion d * s^2 / ((G.q:ℝ) * G.scale U i ^ d.toNat) := by
  have hρ := Sec1.rhoStarConst_pos d
  have hq := G.grid.positive
  have hl := G.positive_scale hu i
  rw [packet,motion]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) (by positivity)).trans_eq
  field_simp

lemma steep_packet (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (i : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    G.steep U b c i * G.packet U i s * Real.sqrt (G.scale U i) ≤
      motion d * G.scale U 0 * s * min 1 (s/G.q) := by
  have hρ := Sec1.rhoStarConst_pos d
  have hl := G.positive_scale hu i
  rw [mul_right_comm]
  have ht : 0 ≤ G.packet U i s := by unfold packet; positivity
  apply (mul_le_mul_of_nonneg_right (G.steep_normal hu hb hc i) ht).trans_eq
  unfold motion packet
  field_simp

lemma small_packet (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i)
    {s : ℝ} (hs : 0 ≤ s) (h : s ≤ Real.sqrt (polaronR d U)) :
    G.steep U b c i * G.packet U i s ≤ motion d := by
  have hρ := motion_pos d
  have h₀ := G.positive_scale hu 0
  have hR := HubbardSurface.polaronR_pos d hu
  have hsq : s^2 ≤ polaronR d U := (Real.le_sqrt hs hR.le).mp h
  have hq := G.grid.positive
  have hst : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  have ht : 0 ≤ G.packet U i s := by have := G.positive_scale hu i; have := Sec1.rhoStarConst_pos d; unfold packet; positivity
  apply (le_mul_of_one_le_right (mul_nonneg hst ht) (Real.one_le_sqrt.mpr h₁)).trans
  apply (G.steep_packet hu hb hc _ hs).trans
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
  rw [G.q_eq hu]
  field_simp
  nlinarith

end ExactHubbard.Layout
