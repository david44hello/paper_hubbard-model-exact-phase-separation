-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MoveMasks
public import ExactHubbard.PriceProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c : ℝ} {a : V d L} {X : Occupation d L} {T : SetOfSites d L}

def breakScale (d : Dim) (b : ℝ) := 10*motion d / b

lemma packet_fine (hu : 0 < U) (hb : 0 < b) (hs : 1 ≤ G.scale U 0)
    (hl : breakScale d b < G.scale U 0)
    {s : ℝ} (h : 0 ≤ s) (ht : s ≤ Real.sqrt (polaronR d U)) :
    G.packet U 0 s < b/10 := by
  have hR := HubbardSurface.polaronR_pos d hu
  have hp := G.positive_scale hu 0
  have hr := motion_pos d
  have hx := (Real.le_sqrt h hR.le).mp ht
  apply lt_of_le_of_lt (G.packet_bound hu _ h)
  rw [G.q_eq hu,div_lt_iff₀ (by positivity)]
  have h₁ : motion d * polaronR d U < b / 10 * (G.scale U 0 * polaronR d U) := by
    have h' := (div_lt_iff₀ hb).mp hl
    linarith only [mul_lt_mul_of_pos_right h' hR]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx hr.le) (h₁.trans_le ?_)
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ hs)) (by positivity)

lemma fine_move_zero (hu : 0 < U) (hb : 0 < b) (hs : 1 ≤ G.scale U 0)
    (hl : breakScale d b < G.scale U 0) (hR : 1 ≤ polaronR d U)
    (ha : a ∈ G.centers 0) (hcan : G.Canonical)
    (hx : G.readWeight U b c 0 .neither (G.u U X 0 a) ≠ 0) (low : Bool) :
    moveSum (d := d) X (G.fineMask U a low) = 0 := by
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split
  · rename_i he
    have h : |G.u U X 0 a - G.u U (exchanged (d := d) X x y) 0 a| < b/10 := by
      by_cases hq : 2*G.q ≤ L
      · exact ((G.u_hop_le hcan hq (Nat.zero_le _) ha hu X he.1 he.2).trans
          (G.unit_packet hu 0)).trans_lt
          (G.packet_fine hu hb hs hl zero_le_one (Real.one_le_sqrt.mpr hR))
      · rw [G.abs_u_exchange hu X _ _ he.2,G.one_cube hq (Nat.zero_le _) ha,
          G.one_cube hq (Nat.zero_le _) ha,sub_self,abs_zero,zero_div]
        positivity
    rw [G.fineMask_eq hb hx h low,sub_self]; norm_num
  · rfl

lemma fine_zero (hu : 0 < U) (hb : 0 < b) (hs : 1 ≤ G.scale U 0)
    (hl : breakScale d b < G.scale U 0)
    (ha : a ∈ G.centers 0) (hcan : G.Canonical)
    (hx : G.readWeight U b c 0 .neither (G.u U X 0 a) ≠ 0)
    (ht : ((torusGraph d.toNat L).induce (T : Set (V d L))).Connected)
    (hT : (T.card:ℝ) ≤ Real.sqrt (polaronR d U) ∨ Disjoint T (G.support 0 a))
    (low : Bool) : Osc (d := d) (G.fineMask U a low) X T = 0 := by
  refine G.fineMask_osc_zero hb hx (fun Y hY => ?_) low
  rcases hT with h|h
  · by_cases hq : 2*G.q ≤ L
    · exact (G.local_motion hcan (Nat.zero_le _) ha hq hu ht hY).trans_lt
        (G.packet_fine hu hb hs hl (Nat.cast_nonneg _) h)
    · rw [G.u_sub_eq_sum U hY 0 a 1]
      simp only [G.one_cube hq (Nat.zero_le _) ha,sub_self,zero_mul,
        Finset.sum_const_zero,zero_div,abs_zero]
      positivity
  · rw [G.u_eq_of_disjoint U hY h,sub_self,abs_zero]; positivity

lemma fine_uniform (U : ℝ) (a : V d L) (low : Bool) (X : Occupation d L)
    (T : SetOfSites d L) :
    Osc (d := d) (G.fineMask U a low) X T ^ 2 ≤ 16 := by
  have hx := fineAngle_range low (G.u U X 0 a)
  have hπ : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  refine le_trans (osc_bound _ (by norm_num : (0:ℝ) ≤ 4) ?_) (by norm_num)
  intro Y _
  have hy := fineAngle_range low (G.u U Y 0 a)
  have h : |G.fineMask U a low Y - G.fineMask U a low X| ≤ 2 := by
    unfold fineMask
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hπ]
  simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) h 2

end ExactHubbard.Layout
