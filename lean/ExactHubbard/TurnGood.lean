-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnLine
import all FixedU.Large31LineGood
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

namespace Dat

variable [Mesh] {L : ℕ} [NeZero L] {d : Dat L}

/-- **The estimate for one pair.** -/
theorem good_pointAt (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x : T2 L) (s : ℕ)
    (hclose : ∀ i ≤ s, ∀ j ≤ s, ∀ e e', ‖d.V x i e - d.V x j e'‖ ≤ δ / 2) :
    formXYAt δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      (1 + 2 * δ) * ((∑ i ∈ range s, d.dg (stp d.a x i) +
          (δ * (∑ i ∈ range s, d.dg (stp d.a x i) + ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i)) +
            2 * ∑ i ∈ range s, d.er (stp d.a x i) + 6 * (d.jn x + d.nn x) + 6 * (d.jn (stp d.a x s) + d.nn (stp d.a x s)))) ^ 2 +
        turn * (∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) +
          (δ * (∑ i ∈ range s, d.dg (stp d.a x i) + ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i)) +
            2 * ∑ i ∈ range s, d.er (stp d.a x i) + 6 * (d.jn x + d.nn x) + 6 * (d.jn (stp d.a x s) + d.nn (stp d.a x s)))) ^ 2) := by
  have hl1 : 1 ≤ d.l := by omega
  obtain ⟨e0, h01, h02⟩ := own_cell hl1 hL d.v d.ω d.a (stp d.a x 0)
  obtain ⟨es, hs1, hs2⟩ := own_cell hl1 hL d.v d.ω d.a (stp d.a x s)
  choose E hE1 hE2 using fun i => Th_step hl hL x i
  set S1 := ∑ i ∈ range s, d.dg (stp d.a x i) with hS1
  set S2 := ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) with hS2
  set S3 := ∑ i ∈ range s, d.er (stp d.a x i) with hS3
  have hS10 : 0 ≤ S1 := sum_nonneg fun _ _ => d.dg_nonneg _
  have hS20 : 0 ≤ S2 := sum_nonneg fun _ _ => div_nonneg (d.jn_nonneg _) (d.el_nonneg _)
  have hS30 : 0 ≤ S3 := sum_nonneg fun _ _ => er_nonneg d _
  set χ' := d.V x s es with hχ'
  set c : ℕ → ℂ := fun i => ((1 / d.el (stp d.a x i) : ℝ) : ℂ) * (d.U x i ^ 3 * d.jl (stp d.a x i)) with hc
  have hcn : ∀ i, ‖c i‖ = d.jn (stp d.a x i) / d.el (stp d.a x i) := by
    intro i
    have := d.el_nonneg (stp d.a x i)
    simp only [hc]
    rw [norm_mul, norm_mul, norm_pow, d.U_unit, jl_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  set R : ℕ → Fin 2 → ℂ := fun i => (d.gh x (i + 1) - d.gh x i) • (d.U x i • d.av (stp d.a x i) - χ') +
    c i • perp (d.V x i true - χ') + E i with hR
  -- the size of the errors of the steps
  have hRn : ∀ i ∈ range s, ‖R i‖ ≤ δ / 2 * d.dg (stp d.a x i) + δ / 2 * (d.jn (stp d.a x i) / d.el (stp d.a x i)) + d.er (stp d.a x i) := by
    intro i hi
    have hi' : i ≤ s := (mem_range.1 hi).le
    have hth := th_mem hl hL (stp d.a x i)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hE1 i))
    · rw [norm_smul, gh_step, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (d.dg_nonneg _)
      have e : d.U x i • d.av (stp d.a x i) - χ' = ((d.th (stp d.a x i) : ℝ) : ℂ) • (d.V x i false - χ') +
          ((1 - d.th (stp d.a x i) : ℝ) : ℂ) • (d.V x i true - χ') := by
        unfold av V; push_cast; module
      rw [e]
      exact convex_norm hth.1 hth.2 (hclose i hi' s le_rfl false es) (hclose i hi' s le_rfl true es)
    · rw [norm_smul, hcn, norm_perp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hclose i hi' s le_rfl true es) (div_nonneg (d.jn_nonneg _) (d.el_nonneg _))
  -- the sum of the steps
  have hsum : d.Th x s - d.Th x 0 = (d.gh x s - d.gh x 0) • χ' + (∑ i ∈ range s, c i) • perp χ' + ∑ i ∈ range s, R i := by
    rw [← sum_range_sub (d.Th x) s, ← sum_range_sub (d.gh x) s, sum_smul, sum_smul, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hE2 i]
    simp only [hR, hc]
    rw [← perp_sub]
    module
  have hP0 := Th_sub_Ph hl hL x 0 e0
  have hPs := Th_sub_Ph hl hL x s es
  rw [stp_zero] at hP0
  set Et : Fin 2 → ℂ := ∑ i ∈ range s, R i - (d.Th x s - d.Ph x s es) + (d.Th x 0 - d.Ph x 0 e0) with hEt
  have hrel : d.Ph x s es - d.Ph x 0 e0 = (d.gh x s - d.gh x 0) • χ' + (∑ i ∈ range s, c i) • perp χ' + Et := by
    have : d.Ph x s es - d.Ph x 0 e0 = (d.Th x s - d.Th x 0) - (d.Th x s - d.Ph x s es) + (d.Th x 0 - d.Ph x 0 e0) := by abel
    rw [this, hsum, hEt]; abel
  have hEn : ‖Et‖ ≤ δ / 2 * (S1 + S2) + S3 + (2 * d.jn x + 2 * d.nn x) + (2 * d.jn (stp d.a x s) + 2 * d.nn (stp d.a x s)) := by
    have h1 : ‖∑ i ∈ range s, R i‖ ≤ δ / 2 * (S1 + S2) + S3 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum hRn).trans (le_of_eq ?_))
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    have h2 := norm_add_le (∑ i ∈ range s, R i - (d.Th x s - d.Ph x s es)) (d.Th x 0 - d.Ph x 0 e0)
    have h3 := norm_sub_le (∑ i ∈ range s, R i) (d.Th x s - d.Ph x s es)
    linarith
  have hj : ‖∑ i ∈ range s, c i‖ ≤ S2 := (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => hcn i))
  have hgd : ‖d.gh x s - d.gh x 0‖ ≤ S1 := by
    have := gh_path (d := d) x (Nat.zero_le s)
    rwa [← range_eq_Ico] at this
  have hn0 : ‖d.U x 0 ^ 3 * d.nl (stp d.a x 0) e0 (stp d.a x 0)‖ ≤ d.nn x := by
    rw [norm_mul, norm_pow, d.U_unit, one_pow, one_mul, stp_zero]; exact d.nl_le x e0
  have hns : ‖d.U x s ^ 3 * d.nl (stp d.a x s) es (stp d.a x s)‖ ≤ d.nn (stp d.a x s) := by
    rw [norm_mul, norm_pow, d.U_unit, one_pow, one_mul]; exact d.nl_le _ es
  have main := good_formAt hδ hδ1 (d.V_unit x 0 e0) (d.V_unit x s es) (hclose 0 (Nat.zero_le _) s le_rfl e0 es)
    (d.gh x 0) (d.gh x s) _ _ (∑ i ∈ range s, c i) Et hrel
  obtain ⟨a1, a2⟩ := V_own x 0 e0 h01 h02
  obtain ⟨b1, b2⟩ := V_own x s es hs1 hs2
  rw [stp_zero] at a1 a2
  have hv : (fun i => cj (d.V x s es) i * d.gh x s - cj (d.V x 0 e0) i * d.gh x 0) = d.Fg (stp d.a x s) - d.Fg x := by
    funext i; rw [a2, b2]; rfl
  rw [a1, b1, hv] at main
  refine main.trans ?_
  have ha : (0 : ℝ) ≤ turn := turn_nn
  have p1 := d.jn_nonneg x
  have p2 := d.nn_nonneg x
  have p3 := d.jn_nonneg (stp d.a x s)
  have p4 := d.nn_nonneg (stp d.a x s)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ha)) (by linarith)
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith
  · refine pow_le_pow_left₀ (by positivity) ?_ 2
    linarith

/-- The errors go into the constants. -/
lemma absorbAt {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {p r p' R e : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hR0 : 0 ≤ R) (hpp : 0 ≤ p') (he : 0 ≤ e)
    (h : p' + R ≤ 3 * δ * (p + r) + e) :
    (1 + 2 * δ) * ((p + p' + R) ^ 2 + turn * (r + R) ^ 2) ≤ (1 + 1000 * δ) * (p ^ 2 + turn * r ^ 2) + 100 / δ * e ^ 2 := by
  have h0 : ∀ w : ℝ, 0 ≤ w → ∀ y, 0 ≤ y → y ≤ 3 * δ * (p + r) + e →
      (w + y) ^ 2 ≤ (1 + δ) * w ^ 2 + 72 * δ * (p ^ 2 + r ^ 2) + 4 / δ * e ^ 2 := by
    intro w hw y hy hy2
    have h1 : 2 * w * y ≤ δ * w ^ 2 + y ^ 2 / δ := by
      have : 0 ≤ (δ * w - y) ^ 2 / δ := by positivity
      have e1 : (δ * w - y) ^ 2 / δ = δ * w ^ 2 - 2 * w * y + y ^ 2 / δ := by field_simp; ring
      linarith
    have h2 : y ^ 2 ≤ 36 * δ ^ 2 * (p ^ 2 + r ^ 2) + 2 * e ^ 2 := by
      have : y ^ 2 ≤ (3 * δ * (p + r) + e) ^ 2 := by gcongr
      nlinarith [sq_nonneg (3 * δ * (p + r) - e), mul_nonneg (sq_nonneg δ) (sq_nonneg (p - r))]
    have h3 : y ^ 2 ≤ y ^ 2 / δ := by rw [le_div_iff₀ hδ]; nlinarith [sq_nonneg y]
    have h4 : y ^ 2 / δ ≤ 36 * δ * (p ^ 2 + r ^ 2) + 2 / δ * e ^ 2 := by
      rw [div_le_iff₀ hδ]
      have : (36 * δ * (p ^ 2 + r ^ 2) + 2 / δ * e ^ 2) * δ = 36 * δ ^ 2 * (p ^ 2 + r ^ 2) + 2 * e ^ 2 := by field_simp
      rw [this]; exact h2
    have e2 : (4 : ℝ) / δ * e ^ 2 = 2 * (2 / δ * e ^ 2) := by ring
    rw [e2]
    nlinarith
  have h1 := h0 p hp (p' + R) (by linarith) h
  have h2 := h0 r hr R hR0 (by linarith)
  rw [← add_assoc] at h1
  have hed : 0 ≤ e ^ 2 / δ := by positivity
  have e3 : (4 : ℝ) / δ * e ^ 2 = 4 * (e ^ 2 / δ) := by ring
  have e4 : (100 : ℝ) / δ * e ^ 2 = 100 * (e ^ 2 / δ) := by ring
  rw [e3] at h1 h2
  rw [e4]
  have hu : turn ≤ 0.467 := by
    exact turn_hi.le.trans HubbardPlane.sharp_bound
  have hn := turn_nn
  have hP := sq_nonneg p
  have hQ := sq_nonneg r
  have key : (p + p' + R) ^ 2 + turn * (r + R) ^ 2 ≤ (1 + δ) * (p ^ 2 + turn * r ^ 2) + 106 * δ * (p ^ 2 + r ^ 2) + 6 * (e ^ 2 / δ) := by
    have h3 := mul_nonneg hδ.le (add_nonneg hP hQ)
    linarith only [h1,mul_le_mul_of_nonneg_left h2 hn,
      mul_le_mul_of_nonneg_right hu h3,mul_le_mul_of_nonneg_right hu hed,h3,hed]
  have key2 : (1 + δ) * (p ^ 2 + turn * r ^ 2) + 106 * δ * (p ^ 2 + r ^ 2) + 6 * (e ^ 2 / δ) ≤
      (1 + 229 * δ) * (p ^ 2 + turn * r ^ 2) + 6 * (e ^ 2 / δ) := by
    linarith only [mul_nonneg hδ.le hP,mul_nonneg hδ.le hQ,
      mul_le_mul_of_nonneg_right turn_lo (mul_nonneg hδ.le hQ)]
  have h5 : 0 ≤ p ^ 2 + turn * r ^ 2 := by positivity
  calc _ ≤ (1 + 2 * δ) * ((1 + 229 * δ) * (p ^ 2 + turn * r ^ 2) + 6 * (e ^ 2 / δ)) :=
        mul_le_mul_of_nonneg_left (key.trans key2) (by linarith)
    _ ≤ _ := by
        have h6 : (1 + 2 * δ) * (1 + 229 * δ) ≤ 1 + 1000 * δ := by nlinarith
        have h7 := mul_le_mul_of_nonneg_right h6 h5
        have h8 : (1 + 2 * δ) * (6 * (e ^ 2 / δ)) ≤ 100 * (e ^ 2 / δ) := by nlinarith
        nlinarith

/-- The estimate for one pair in a good window, with the local energies. -/
theorem good_point_twoAt (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκδ : d.κ ≤ δ) (x : T2 L) (s : ℕ) (hgood : d.Good δ x s) :
    formXYAt δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      (1 + 1000 * δ) * ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + turn * (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
        200000 / δ * ((∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 +
          (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 + d.hW x + d.hW (stp d.a x s)) := by
  obtain ⟨g1, g2, g3⟩ := hgood
  have hdr : ∀ i < s, ¬d.Dr (stp d.a x i) := by
    intro i hi
    have := g1 (4 * d.l + i) (by omega)
    rwa [stp_bk_add] at this
  have hww : ∀ i ≤ s, d.WW (stp d.a x i) := by
    intro i hi
    have := ww_of_window hl hL hb (bk d.a x (4 * d.l)) (s + 8 * d.l) g1 (4 * d.l + i) (by omega) (by omega)
    rwa [stp_bk_add] at this
  have hw0 : d.WW x := by have := hww 0 (Nat.zero_le _); rwa [stp_zero] at this
  refine (good_pointAt hl hL hδ hδ1 x s g3).trans ?_
  have a1 : ∑ i ∈ range s, d.dg (stp d.a x i) ≤ ∑ i ∈ range s, d.gS (stp d.a x i) + ∑ i ∈ range s, d.gW (stp d.a x i) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun i hi => dg_le (hdr i (mem_range.1 hi))
  have a2 : ∑ i ∈ range s, d.jn (stp d.a x i) / d.el (stp d.a x i) = ∑ i ∈ range s, d.jW (stp d.a x i) := by
    refine sum_congr rfl fun i hi => ?_
    unfold jW; rw [ite_eq_left (hww i (mem_range.1 hi).le)]
  have a3 : ∑ i ∈ range s, d.er (stp d.a x i) ≤ δ * ∑ i ∈ range s, d.jW (stp d.a x i) + 2 * ∑ i ∈ range s, d.tn (stp d.a x i) +
      ∑ i ∈ range s, d.nS (stp d.a x i) + ∑ i ∈ range s, d.nK (stp d.a x i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i hi => er_le hl hL hκ hκδ (hdr i (mem_range.1 hi)) (hww i (mem_range.1 hi).le)
  have b1 := jn_nn_sq hl hL hw0
  have b2 := jn_nn_sq hl hL (hww s le_rfl)
  have c1 := add_nonneg (d.jn_nonneg x) (d.nn_nonneg x)
  have c2 := add_nonneg (d.jn_nonneg (stp d.a x s)) (d.nn_nonneg (stp d.a x s))
  have c3 : 0 ≤ ∑ i ∈ range s, d.er (stp d.a x i) := sum_nonneg fun _ _ => er_nonneg d _
  have c4 : 0 ≤ ∑ i ∈ range s, d.dg (stp d.a x i) := sum_nonneg fun _ _ => d.dg_nonneg _
  have c5 : 0 ≤ ∑ i ∈ range s, d.gS (stp d.a x i) := sum_nonneg fun _ _ => d.gS_nonneg _
  have c6 : 0 ≤ ∑ i ∈ range s, d.gW (stp d.a x i) := sum_nonneg fun _ _ => d.gW_nonneg _
  have c7 : 0 ≤ ∑ i ∈ range s, d.jW (stp d.a x i) := sum_nonneg fun _ _ => d.jW_nonneg _
  have c8 : 0 ≤ ∑ i ∈ range s, d.tn (stp d.a x i) := sum_nonneg fun _ _ => d.tn_nonneg _
  have c9 : 0 ≤ ∑ i ∈ range s, d.nS (stp d.a x i) := sum_nonneg fun _ _ => d.nS_nonneg _
  have c10 : 0 ≤ ∑ i ∈ range s, d.nK (stp d.a x i) := sum_nonneg fun _ _ => d.nK_nonneg _
  rw [a2]
  generalize ∑ i ∈ range s, d.dg (stp d.a x i) = D at *
  generalize ∑ i ∈ range s, d.er (stp d.a x i) = Er at *
  generalize ∑ i ∈ range s, d.gS (stp d.a x i) = P at *
  generalize ∑ i ∈ range s, d.gW (stp d.a x i) = P' at *
  generalize ∑ i ∈ range s, d.jW (stp d.a x i) = J at *
  generalize ∑ i ∈ range s, d.tn (stp d.a x i) = T at *
  generalize ∑ i ∈ range s, d.nS (stp d.a x i) = NS at *
  generalize ∑ i ∈ range s, d.nK (stp d.a x i) = NK at *
  generalize d.jn x + d.nn x = e0 at *
  generalize d.jn (stp d.a x s) + d.nn (stp d.a x s) = e1 at *
  have hD : δ * (D + J) ≤ δ * (P + J) + P' := by nlinarith
  have habs := absorbAt hδ hδ1 (p := P) (r := J) (p' := P') (R := δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)
    (e := 2 * P' + 4 * T + 2 * NS + 2 * NK + 6 * e0 + 6 * e1) c5 c7 (by positivity) c6 (by positivity)
    (by nlinarith [mul_nonneg hδ.le c5, mul_nonneg hδ.le c7])
  have ha : (0 : ℝ) ≤ turn := turn_nn
  have hstep : (1 + 2 * δ) * ((D + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2 + turn * (J + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2) ≤
      (1 + 2 * δ) * ((P + P' + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2 +
        turn * (J + (δ * (D + J) + 2 * Er + 6 * e0 + 6 * e1)) ^ 2) := by
    gcongr
  refine hstep.trans (habs.trans (add_le_add le_rfl ?_))
  have hsq := six_sq P' T NS NK b1 b2
  calc 100 / δ * _ ≤ 100 / δ * (2000 * (P' ^ 2 + T ^ 2 + NS ^ 2 + NK ^ 2 + d.hW x + d.hW (stp d.a x s))) := by gcongr
    _ = _ := by ring

end Dat
end SquareTJ.Large31.Ln
