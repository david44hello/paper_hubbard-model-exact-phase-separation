-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnGood
public import ExactHubbard.TurnBill
import all FixedU.Large31LineTotal
import all FixedU.Large31LinesBound
import all FixedU.GainQuarter
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

namespace SquareTJ.Large31.Ln

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardDoping.Spin HubbardPlane HubbardPlane.Ln WeakExchange.Flex Finset
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open scoped ComplexConjugate

variable [Mesh] {L : ℕ} [NeZero L]

namespace Dat

variable {d : Dat L}

open Classical in
/-- **The pairs with the distance `s`.** -/
theorem pairs_sumAt (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκδ : d.κ ≤ δ) (s : ℕ) (hs : d.l ≤ s) :
    torQAt δ d.cb d.Fg d.a s ≤
      (1 + 1000 * δ) * (d.EgS + turn * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) +
        ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have ha : (0 : ℝ) ≤ turn := turn_nn
  set Rg : T2 L → ℝ := fun x =>
    (1 + 1000 * δ) * ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + turn * (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
      200000 / δ * ((∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
        (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 + d.hW x + d.hW (stp d.a x s)) with hRg
  have hRg0 : ∀ x, 0 ≤ Rg x := by
    intro x
    have h1 := d.hW_nonneg x
    have h2 := d.hW_nonneg (stp d.a x s)
    have h3 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [hRg]
    positivity
  set fB : T2 L → ℝ := fun x => if d.Bad δ x s then 2 * ‖d.g x‖ ^ 2 else 0 with hfB
  have hfB0 : ∀ x, 0 ≤ fB x := by intro x; simp only [hfB]; split_ifs <;> positivity
  -- one pair
  have one : ∀ x, formXYAt δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      Rg x + fB x + fB (stp d.a x s) := by
    intro x
    by_cases hg : d.Good δ x s
    · have h1 := good_point_twoAt hl hL hb hκ hδ hδ1 hκδ x s hg
      have h2 : (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 ≤ δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := by
        have h3 := tn_window hl hL x (range s)
        have h4 : ∑ i ∈ range s, d.ta (stp d.a x i) ≤ δ ^ 2 := by
          refine le_trans ?_ hg.2.1
          calc _ = ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) := sum_congr rfl fun i _ => by rw [stp_bk_add]
            _ ≤ ∑ i ∈ range (4 * d.l), d.ta (stp d.a (bk d.a x (4 * d.l)) i) +
                ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) :=
                le_add_of_nonneg_left (sum_nonneg fun _ _ => d.ta_nonneg _)
            _ = ∑ i ∈ range (4 * d.l + s), d.ta (stp d.a (bk d.a x (4 * d.l)) i) := (sum_range_add _ _ _).symm
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => d.ta_nonneg _
        have h5 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [div_mul_eq_mul_div, le_div_iff₀ hl0, mul_comm]
        exact h3.trans (mul_le_mul_of_nonneg_right h4 h5)
      have h6 : formXYAt δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤ Rg x := by
        refine h1.trans ?_
        simp only [hRg]
        gcongr
      linarith [hfB0 x, hfB0 (stp d.a x s)]
    · obtain ⟨b1, b2⟩ := bad_of_pair hg
      have h1 := (formXY_leAt δ (d.cb_unit x) (d.cb_unit (stp d.a x s)) (d.Fg (stp d.a x s) - d.Fg x)).trans (sq2_sub _ _)
      rw [sq2_Fg, sq2_Fg] at h1
      have e1 : fB x = 2 * ‖d.g x‖ ^ 2 := ite_eq_left b1
      have e2 : fB (stp d.a x s) = 2 * ‖d.g (stp d.a x s)‖ ^ 2 := ite_eq_left b2
      linarith [hRg0 x]
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset (T2 L))) => one x
  rw [sum_add_distrib, sum_add_distrib, sum_stp d.a fB s] at hsum
  -- the sums over the torus
  have hRs : ∑ x, Rg x ≤ (s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + turn * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) := by
    have t1 := window_sq d.a d.gS s
    have t2 := window_sq d.a d.jW s
    have t3 := wall_window_sq (by omega) hL d.v d.a d.gW gW_wall s hs
    have t4 := sum_window d.a (fun x => d.nW x ^ 2) s
    have t5 := window_sq d.a d.nS s
    have t6 := wall_window_sq (by omega) hL d.v d.a d.nK nK_wall s hs
    have t7 := sum_stp d.a d.hW s
    have t8 : ∑ x, d.hW x = (d.l : ℝ) ^ 2 * d.EjW + d.EnW := by
      unfold hW EjW EnW; rw [sum_add_distrib, mul_sum]
    have e : ∑ x, Rg x = (1 + 1000 * δ) * (∑ x, (∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 +
          turn * ∑ x, (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
        200000 / δ * (∑ x, (∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ x, ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
          ∑ x, (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + ∑ x, (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 +
          ∑ x, d.hW x + ∑ x, d.hW (stp d.a x s)) := by
      simp only [hRg, sum_add_distrib, ← mul_sum]
    rw [e, t4, t7, t8]
    calc _ ≤ (1 + 1000 * δ) * ((s : ℝ) ^ 2 * d.EgS + turn * ((s : ℝ) ^ 2 * d.EjW)) +
          200000 / δ * (3 * (s : ℝ) ^ 2 / d.l * d.EgW + δ ^ 2 / d.l * (s * d.EnW) + (s : ℝ) ^ 2 * d.EnS +
            3 * (s : ℝ) ^ 2 / d.l * d.EnK + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) := by
          unfold EgS EjW EgW EnW EnS EnK
          gcongr
      _ = _ := by field_simp; ring
  have hfin : torQAt δ d.cb d.Fg d.a s = 1 / (s : ℝ) ^ 2 *
      ∑ x, formXYAt δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) := rfl
  have hB : ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) = 1 / (s : ℝ) ^ 2 * (∑ x, fB x + ∑ x, fB x) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hfB]
    split_ifs <;> ring
  rw [hfin, hB]
  calc _ ≤ 1 / (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + turn * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) + (∑ x, fB x + ∑ x, fB x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by rw [mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

end Dat
end SquareTJ.Large31.Ln

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardDoping.Spin HubbardPlane HubbardPlane.Ln WeakExchange.Flex Finset
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt

namespace Ln

open Classical in
/-- The pairs of all distances, before the bad pairs are estimated. -/
lemma avg_pairsAt [Mesh] {L : ℕ} [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ) (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hκδ' : d.κ ≤ δ) (hn1 : 1 ≤ n₀) (hs5 : 5 * d.l ≤ s₀) (hr : (d.l : ℝ) / s₀ ≤ δ) :
    scaleAvg n₀ s₀ (torQAt δ d.cb d.Fg d.a) ≤
      ((1 + 1000 * δ) * (d.EgS + turn * d.EjW) + 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK +
        2 * δ ^ 2 * d.EjW)) +
        ∑ x, 4 * ‖d.g x‖ ^ 2 * scaleAvg n₀ s₀ (fun s => if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) := by
  have hs1 : 1 ≤ s₀ := by omega
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by exact_mod_cast hs5
  have p2 := d.EjW_nonneg
  have p4 := d.EnW_nonneg
  rw [← avg_split n₀ s₀ hn1 hs1]
  refine avg_mono n₀ s₀ fun s h1 _ => ?_
  refine (Dat.pairs_sumAt hl hL hb hκ hδ hδ1 hκδ' s (by omega)).trans ?_
  have hss : (s₀ : ℝ) ≤ s := by exact_mod_cast h1
  have hsp : (0 : ℝ) < s := by linarith
  have q1 : δ ^ 2 / (d.l * s) * d.EnW ≤ 1 / (s₀ * d.l) * d.EnW := by
    refine mul_le_mul_of_nonneg_right ?_ p4
    rw [mul_comm (d.l : ℝ)]
    gcongr
    exact pow_le_one₀ hδ.le hδ1
  have q2 : 2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ 2 * δ ^ 2 * d.EjW + 2 / (s₀ * d.l) * d.EnW := by
    have r1 : 2 / (s : ℝ) ^ 2 * (d.l : ℝ) ^ 2 ≤ 2 * δ ^ 2 := by
      calc _ ≤ 2 / (s₀ : ℝ) ^ 2 * (d.l : ℝ) ^ 2 := by gcongr
        _ = 2 * ((d.l : ℝ) / s₀) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have r2 : 2 / (s : ℝ) ^ 2 ≤ 2 / (s₀ * d.l) := by
      have : (s₀ : ℝ) * d.l ≤ s ^ 2 := by nlinarith
      gcongr
    have r3 := mul_le_mul_of_nonneg_right r1 p2
    have r4 := mul_le_mul_of_nonneg_right r2 p4
    linarith
  have q3 : (3 : ℝ) / (s₀ * d.l) * d.EnW = 1 / (s₀ * d.l) * d.EnW + 2 / (s₀ * d.l) * d.EnW := by ring
  have q4 : 3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
      2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
      3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW := by
    rw [q3]; linarith
  have q5 := mul_le_mul_of_nonneg_left q4 (show (0 : ℝ) ≤ 200000 / δ by positivity)
  linarith

end Ln
end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardDoping.Spin HubbardPlane HubbardPlane.Ln WeakExchange.Flex Finset
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt

namespace Ln

set_option maxHeartbeats 1000000 in
/-- Line estimate for every threshold up to 1/16. Using a quarter of the input tolerance costs a factor of 64 in the bad-pair estimate. -/
theorem line_dir_quarterAt : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L] (d : Dat L) (δ : ℝ) (n₀ s₀ : ℕ) (w β₁ : ℝ), 0 < δ → δ ≤ 1 / 16 →
    1 / δ ^ 3 ≤ 64 * n₀ → 1 ≤ n₀ → 5 ≤ d.l → 1 ≤ d.b → 0 < d.κ → d.κ ≤ δ ^ 2 → (d.l : ℝ) / δ ^ 4 ≤ s₀ → 2 ^ (n₀ + 3) * s₀ ≤ L →
    1 / δ ^ 3 ≤ w * d.l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
    (∀ x, d.Dr x → (d.g x = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω x) ∧
      (d.g (x + ee d.a) = 0 ∨ Marked d.b d.κ d.l d.v d.Y d.ω (x + ee d.a))) →
    scaleAvg n₀ s₀ (torQAt δ d.cb d.Fg d.a) ≤
      (1 + C * δ) * (d.EgS + turn * d.EjW) + C * δ * (w * d.EgW + β₁ * d.Emk) +
        C / δ ^ 2 * (1 / (s₀ * d.l) * d.EnW + d.EnS + 1 / d.l * d.EnK) := by
  classical
  obtain ⟨J, hJ, hbad⟩ := Dat.bad_sum
  let K := 64 * J
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨2000000 + 10 * K, by linarith, ?_⟩
  intro _ L _ d δ n₀ s₀ w β₁ hδ hδC hn hn1 hl hb hκ hκδ hls hLL hwl hw hβ hβs hmark
  have hδ5 : δ < 1 / 5 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hl1 : (1 : ℝ) ≤ d.l := by exact_mod_cast (by omega : 1 ≤ d.l)
  have hls' : (d.l : ℝ) ≤ s₀ * δ ^ 4 := by rwa [div_le_iff₀ (by positivity)] at hls
  have h4 : δ ^ 4 ≤ 1 / 5 := by
    calc δ ^ 4 ≤ (1 / 5) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  have hs5' : 5 * (d.l : ℝ) ≤ s₀ := by
    have : (s₀ : ℝ) * δ ^ 4 ≤ s₀ * (1 / 5) := by gcongr
    linarith
  have hs5 : 5 * d.l ≤ s₀ := by exact_mod_cast hs5'
  have hs1 : 1 ≤ s₀ := by omega
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs1
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn1
  have hκδ' : d.κ ≤ δ := hκδ.trans (by nlinarith)
  have hL : 2 * d.l ≤ L := by
    have : 2 * s₀ ≤ 2 ^ (n₀ + 3) * s₀ := Nat.mul_le_mul_right _ (by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n₀ + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have p1 := d.EgS_nonneg
  have p2 := d.EjW_nonneg
  have p3 := d.EgW_nonneg
  have p4 := d.EnW_nonneg
  have p5 := d.EnS_nonneg
  have p6 := d.EnK_nonneg
  have p7 := d.Emk_nonneg
  have hr : (d.l : ℝ) / s₀ ≤ δ := by
    rw [div_le_iff₀ hs0]
    have : δ ^ 4 ≤ δ := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ δ * 1 := by gcongr; exact pow_le_one₀ hδ.le hδ1
        _ = δ := mul_one _
    nlinarith
  have havg := avg_pairsAt d δ n₀ s₀ hl hL hb hκ.le hδ hδ1 hκδ' hn1 hs5 hr
  have hb2 := hbad L d δ n₀ s₀ hl hb hκ.le (hκδ'.trans hδ1) hδ hδ1 hn1 hs5 hLL hmark
  refine (havg.trans (add_le_add le_rfl hb2)).trans ?_
  -- the constants
  have k1 : J / (n₀ * δ ^ 2) ≤ K * δ := by
    have : 1 ≤ 64 * n₀ * δ ^ 3 := by rwa [div_le_iff₀ (by positivity)] at hn
    rw [div_le_iff₀ (by positivity)]
    calc J = J * 1 := (mul_one J).symm
      _ ≤ J * (64 * n₀ * δ ^ 3) := by gcongr
      _ = _ := by unfold K; ring
  have k2 : 1 / (d.l : ℝ) ≤ δ ^ 3 * w := by
    rw [div_le_iff₀ (by positivity)] at hwl ⊢
    linarith
  have k3 : 1 / (s₀ : ℝ) ≤ δ * β₁ := by rw [div_le_iff₀ hs0]; exact hβs
  have hnz : 0 ≤ 1 / (s₀ * d.l) * d.EnW := by positivity
  have hkz : 0 ≤ 1 / d.l * d.EnK := by positivity
  set A1 := 1 / (s₀ * d.l) * d.EnW with hA1
  set A2 := 1 / d.l * d.EnK with hA2
  have m1 : 1 / (d.l : ℝ) * d.EgW ≤ δ ^ 2 * (δ * (w * d.EgW)) := by
    calc _ ≤ δ ^ 3 * w * d.EgW := by gcongr
      _ = _ := by ring
  have m2 : 1 / (s₀ : ℝ) * d.Emk ≤ δ * (β₁ * d.Emk) := by
    calc _ ≤ δ * β₁ * d.Emk := by gcongr
      _ = _ := by ring
  have m3 : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤ d.EjW + A1 := by
    have e : 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) = (d.l : ℝ) / s₀ * d.EjW + A1 := by rw [hA1]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right (hr.trans hδ1) p2
    linarith
  have hWw : 0 ≤ w * d.EgW := by positivity
  have hMm : 0 ≤ β₁ * d.Emk := by positivity
  have hd2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z1 : δ ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc δ * δ ^ 2 = δ ^ 3 := by ring
      _ ≤ 1 := pow_le_one₀ hδ.le hδ1
  have z2 : 1 / δ ≤ 1 / δ ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hN0 : 0 ≤ A1 + d.EnS + A2 := by positivity
  -- the first part
  have f1 : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) ≤
      600000 * (δ * (w * d.EgW)) + 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) + 400000 * (δ * d.EjW) := by
    have e : 200000 / δ * (3 / d.l * d.EgW + 3 / (s₀ * d.l) * d.EnW + d.EnS + 3 / d.l * d.EnK + 2 * δ ^ 2 * d.EjW) =
        600000 * (1 / δ * (1 / (d.l : ℝ) * d.EgW)) + 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) + 400000 * (δ * d.EjW) := by
      rw [hA1, hA2]; field_simp; ring
    rw [e]
    have g1 : 1 / δ * (1 / (d.l : ℝ) * d.EgW) ≤ δ * (w * d.EgW) := by
      calc _ ≤ 1 / δ * (δ ^ 2 * (δ * (w * d.EgW))) := by gcongr
        _ = δ * (δ * (w * d.EgW)) := by field_simp
        _ ≤ 1 * (δ * (w * d.EgW)) := by gcongr
        _ = _ := one_mul _
    have g2 : 1 / δ * (600000 * A1 + 200000 * d.EnS + 600000 * A2) ≤ 600000 * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
      calc _ ≤ 1 / δ ^ 2 * (600000 * (A1 + d.EnS + A2)) := by gcongr; linarith
        _ = _ := by ring
    linarith
  -- the second part
  have f2 : J / (n₀ * δ ^ 2) * (d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk +
        1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) ≤
      K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + 1 / δ ^ 2 * (A1 + d.EnS + A2)) := by
    have g0 : 0 ≤ 1 / (d.l : ℝ) * d.EgW := by positivity
    have g1 : d.EgS + d.EjW + d.EnS + 1 / d.l * (d.EgW + d.EnK) + 1 / s₀ * d.Emk + 1 / (s₀ * d.l) * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) ≤
        d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by
      have h1 : 1 / (d.l : ℝ) * (d.EgW + d.EnK) = 1 / d.l * d.EgW + A2 := by rw [hA2]; ring
      have h2 : δ ^ 2 * (δ * (w * d.EgW)) ≤ 1 * (1 * (w * d.EgW)) := by gcongr
      have h3 : δ * (β₁ * d.Emk) ≤ 1 * (β₁ * d.Emk) := by gcongr
      rw [h1]; linarith
    have g2 : 0 ≤ d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2) := by positivity
    calc _ ≤ J / (n₀ * δ ^ 2) * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ ≤ K * δ * (d.EgS + 2 * d.EjW + w * d.EgW + β₁ * d.Emk + (A1 + d.EnS + A2)) := by gcongr
      _ = K * (δ * d.EgS + 2 * (δ * d.EjW) + δ * (w * d.EgW) + δ * (β₁ * d.Emk) + δ * (A1 + d.EnS + A2)) := by ring
      _ ≤ _ := by gcongr
  refine (add_le_add (add_le_add le_rfl f1) f2).trans ?_
  have e : (2000000 + 10 * K) / δ ^ 2 * (A1 + d.EnS + A2) = (2000000 + 10 * K) * (1 / δ ^ 2 * (A1 + d.EnS + A2)) := by ring
  rw [e]
  have n1 : 0 ≤ 1 / δ ^ 2 * (A1 + d.EnS + A2) := by positivity
  have n2 : 0 ≤ δ * d.EgS := by positivity
  have n3 : 0 ≤ δ * d.EjW := by positivity
  have n4 : 0 ≤ δ * (w * d.EgW) := by positivity
  have n5 : 0 ≤ δ * (β₁ * d.Emk) := by positivity
  have hK0 : 0 ≤ K := by linarith
  have w1 := mul_nonneg hK0 n1
  have w2 := mul_nonneg hK0 n2
  have w3 := mul_nonneg hK0 n3
  have w4 := mul_nonneg hK0 n4
  have w5 := mul_nonneg hK0 n5
  linarith only [n1,n2,n3,n4,n5,w1,w2,w3,w4,w5,
    mul_le_mul_of_nonneg_right turn_lo n3,mul_le_mul_of_nonneg_right turn_lo w3]

end Ln
end SquareTJ.Large31
