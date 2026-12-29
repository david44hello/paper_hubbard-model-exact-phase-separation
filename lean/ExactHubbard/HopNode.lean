-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.UnitHop
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {Z : Interaction d} {U b c C C₀ ε S : ℝ} {i : ℕ} {a : V d L}

lemma unit_packet (hu : 0 < U) (i : ℕ) :
    16 / (G.q:ℝ) / (rhoStarConst d * G.scale U i ^ d.toNat) ≤ G.packet U i 1 := by
  have hq : (1:ℝ) ≤ G.q := by exact_mod_cast G.grid.positive
  have hρ := Sec1.rhoStarConst_pos d
  have hs := G.positive_scale hu i
  rw [packet,min_eq_right (div_le_one_of_le₀ hq (zero_le_one.trans hq))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_one,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

lemma unit_small (hu : 0 < U) (hi : 1 ≤ G.scale U i)
    (hq : motion d ≤ (G.q:ℝ)) : G.packet U i 1 ≤ 1 := by
  apply (G.packet_bound hu i zero_le_one).trans
  rw [one_pow,mul_one]
  have hp := G.positive_scale hu i
  have hq' := G.grid.positive
  exact div_le_one_of_le₀ (hq.trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hi))) (by positivity)

def basePrice (U b c : ℝ) (i : ℕ) (a : V d L) (low : Bool) (X : Occupation d L) :=
  G.steep U b c i ^ 2 * G.strength U b c i low (G.u U X i a) * G.edgeRatio U i a X

def hopConst (d : Dim) := 32 * Real.exp (2*motion d) * edgeConst d

lemma hopConst_nn (d : Dim) : 0 ≤ hopConst d := by
  have := Sec1.rhoStarConst_pos d
  unfold hopConst edgeConst
  positivity

lemma hop_bound (hcan : G.Canonical) (hq : 2*G.q ≤ L)
    (hi : i ≤ G.k) (ha : a ∈ G.centers i) (hu : 0 < U) (hs : 1 ≤ G.scale U 0)
    (hl : 1 ≤ G.scale U i) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hc : c ∈ Set.Ioc (0:ℝ) 1)
    (hR : 1 ≤ polaronR d U) (hm : motion d ≤ (G.q:ℝ))
    (hK : 1 ≤ G.steep U b c i * (gap b i / 12)) (low : Bool) (X : Occupation d L) :
    moveSum (d := d) X (G.testAngle U b c i a low) ≤
      hopConst d * G.basePrice U b c i a low X := by
  let W := G.strength U b c i low (G.u U X i a)
  let A := 32 * G.steep U b c i ^ 2 * Real.exp (2*motion d) * W
  have hw : 0 ≤ W := G.strength_nn _ _ _ _ _ _
  have hA : 0 ≤ A := by unfold A; positivity
  have hx (x y : V d L) (hxy : (torusGraph d.toNat L).Adj x y ∧
      occupancy (d := d) X x ≠ 1 ∧ occupancy (d := d) X y = 1) :
      |G.u U X i a - G.u U (exchanged (d := d) X x y) i a| ≤ G.packet U i 1 :=
    (G.u_hop_le hcan hq hi ha hu X hxy.1 hxy.2).trans (G.unit_packet hu i)
  by_cases hv : G.u U X i a ≤ 4
  · apply le_trans _ ((mul_le_mul_of_nonneg_left
      (G.hop_sum hcan hq hi ha hu hs hl X hv) hA).trans_eq
      (show A * (edgeConst d * G.edgeRatio U i a X) =
        hopConst d * G.basePrice U b c i a low X by unfold A W hopConst basePrice; ring))
    rw [moveSum,moveSum,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split
    · rename_i hxy
      let v := G.u U (exchanged (d := d) X x y) i a
      let u := G.u U X i a
      have hd : |v-u| ≤ G.packet U i 1 := by rw [abs_sub_comm]; exact hx x y hxy
      have h₁ := G.response hb hK (le_refl |v-u|) low
      have h₂ := G.small_packet hu hb hc hl zero_le_one (Real.one_le_sqrt.mpr hR)
      have ht : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
      have h₃ := (min_le_left (G.steep U b c i * |v-u|)
        (G.steep U b c i * gap b i)).trans ((mul_le_mul_of_nonneg_left hd ht).trans h₂)
      change (G.angle U b c i low u - G.angle U b c i low v)^2 ≤ A*(u-v)^2
      rw [sub_sq_comm,sub_sq_comm u v]
      apply h₁.trans
      rw [sq_abs]
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 2)))
        (by positivity)) hw).trans_eq
      change _ = (32 * G.steep U b c i ^ 2 * Real.exp (2*motion d) * W)*(v-u)^2
      ring
    · simp
  · have he : moveSum (d := d) X (G.testAngle U b c i a low) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split
      · rename_i hxy
        have h' := (abs_le.mp ((hx x y hxy).trans (G.unit_small hu hl hm))).2
        rw [testAngle,testAngle,G.high_plateau hb (by linarith : 3 ≤ G.u U X i a),
          G.high_plateau hb (by linarith),sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
      · rfl
    rw [he]
    exact mul_nonneg (hopConst_nn d)
      (mul_nonneg (mul_nonneg (sq_nonneg _) hw) (G.edge_nn hu _ _ _))

end ExactHubbard.Layout
