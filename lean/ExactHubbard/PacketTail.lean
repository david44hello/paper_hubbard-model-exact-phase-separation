-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SteepControl
public import ExactHubbard.UniformTail
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c s S : ℝ} {i : ℕ}

def expLoss (U b c : ℝ) (i : ℕ) (s : ℝ) :=
  min (G.steep U b c i * G.packet U i s) (G.steep U b c i * gap b i)

def largeFactor (d : Dim) (S : ℝ) := 4^6 * motion d ^ 5 * (S+1)^6

lemma large_pos (d : Dim) (hs : 1 ≤ S) : 0 < largeFactor d S := by
  have := motion_pos d
  unfold largeFactor; positivity

/-- Five powers of the displacement estimate and one of the window
width cancel the entire sixth power of the square-root scale factor
in both dimensions. -/
lemma loss_six (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i) (hs : 0 ≤ s) :
    G.expLoss U b c i s ^ 6 ≤ motion d ^ 5 * G.scale U 0 ^ 6 * s ^ 5 := by
  let ℓ := G.scale U i
  let t := G.scale U 0
  let m := G.expLoss U b c i s
  have ht : 0 < t := G.positive_scale hu 0
  have hl : 0 < ℓ := G.positive_scale hu i
  have hd := motion_pos d
  have hK : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  have hh : 0 ≤ G.packet U i s := by
    have := Sec1.rhoStarConst_pos d
    have := G.positive_scale hu i
    unfold packet; positivity
  have hg := (prior_gap hb.1 i).1
  have hm : 0 ≤ m := le_min (mul_nonneg hK hh) (mul_nonneg hK hg.le)
  have ha : m * Real.sqrt ℓ ≤ motion d * t * s :=
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg ℓ)).trans
      (G.steep_packet hu hb hc i hs)).trans
        (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  have hz : m * Real.sqrt ℓ ≤ t * ℓ^3 := by
    have he : m ≤ G.steep U b c i :=
      (min_le_right _ _).trans (mul_le_of_le_one_right hK (gap_le_one hb _))
    exact ((mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg ℓ)).trans
      (G.steep_normal hu hb hc i)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by cases d <;> decide : d.toNat ≤ 3)) ht.le)
  have hx := mul_le_mul (pow_le_pow_left₀ (by positivity) ha 5) hz (by positivity) (by positivity)
  rw [← pow_succ,mul_pow,show Real.sqrt ℓ ^ 6 = ℓ^3 by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,Real.sq_sqrt hl.le]] at hx
  apply le_of_mul_le_mul_right _ (pow_pos hl 3)
  exact hx.trans_eq (by change _ = motion d ^ 5 * t ^ 6 * s ^ 5 * ℓ^3; ring)

lemma loss_large (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i) (hs : 0 ≤ s)
    (ht : G.scale U 0 ≤ S+1) {κ : ℝ} (hk : 0 ≤ κ) (h : largeFactor d S ≤ κ^6*s) :
    2*G.expLoss U b c i s ≤ κ*s/2 := by
  have hd := motion_pos d
  have h₀ := G.positive_scale hu 0
  have hx := G.loss_six hu hb hc h₁ hs
  have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h₀.le ht 6) (show 0 ≤ motion d ^ 5 by positivity))
    (show 0 ≤ s^5 by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ s^5 by positivity)
  unfold largeFactor at he
  linarith only [hx,hz,he]

lemma loss_small (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hc : c ∈ Set.Ioc (0:ℝ) 1) (h₁ : 1 ≤ G.scale U i) (hs : 0 ≤ s)
    (h : s ≤ Real.sqrt (polaronR d U)) :
    G.expLoss U b c i s ≤ motion d :=
  (min_le_left _ _).trans (G.small_packet hu hb hc h₁ hs h)

end ExactHubbard.Layout
