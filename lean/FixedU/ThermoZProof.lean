-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HPacking
public import FixedU.Stable
public import FixedU.ZPackTiles
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro WeakExchange
open scoped BigOperators InnerProductSpace

/-! # Proof of `FixedU.ThermoZ`: thermodynamic limit and convexity for `Perturbation.Admissible` -/

/-- Penalty slope for uncovered volume in single-block template packing. -/
def zPenalty (d : Dim) (J C₀ ε : ℝ) : ℝ :=
  zBulkBound d J C₀ ε + zRestCost d J C₀ ε

lemma zPenalty_nonneg (d : Dim) {J C₀ ε : ℝ} (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    0 ≤ zPenalty d J C₀ ε :=
  add_nonneg (zBulkBound_nonneg d hj hc he) (zRestCost_nonneg d hj hc he)

section SingleTemplate

variable {d : Dim} {Z : Perturbation d} {J C₀ ε : ℝ}

/-- Single-population specialization of `rawZ_pack_two`. -/
theorem rawZ_repeat_upper_q (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hc : 0 ≤ C₀)
    {L M k m q : ℕ}
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M)
    (hLr : 2 * Z.range < L) (hbig : L + 2 ≤ M)
    (hk : k ≤ torusSites d L) (hM : m ≤ torusSites d M)
    (hqQ : q ≤ boxCount d.toNat L M)
    (hqk : q * k ≤ m)
    (hqe : q * (torusSites d L - k) ≤ torusSites d M - m) :
    rawZ Z J M m ≤
      rawZ Z J L k + zSurfCost d Z J C₀ ε / L +
        zPenalty d J C₀ ε *
          (1 - (q : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat) := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  have hpack := rawZ_pack_two hA hj hc (h₁ := k) (h₂ := 0) (q₁ := q) (q₂ := 0)
    hl hm hLr hbig hk (Nat.zero_le _) hM
    (by simpa using hqQ) (by simpa using hqk) (by simpa using hqe)
  dsimp only at hpack
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero] at hpack
  set α : ℝ := (q : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat
  have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) d.toNat
  have hqB : q * L ^ d.toNat ≤ M ^ d.toNat := by
    have h1 : q ≤ (M / L) ^ d.toNat := hqQ
    have h2 : (M / L) * L ≤ M := Nat.div_mul_le_self M L
    calc q * L ^ d.toNat
        ≤ (M / L) ^ d.toNat * L ^ d.toNat := Nat.mul_le_mul_right _ h1
      _ = ((M / L) * L) ^ d.toNat := (Nat.mul_pow _ _ _).symm
      _ ≤ M ^ d.toNat := Nat.pow_le_pow_left h2 _
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hMpow]
    exact_mod_cast hqB
  have hlowL : -zBulkBound d J C₀ ε ≤ rawZ Z J L k :=
    (abs_le.mp (abs_rawZ_le hA hLr hl hj hc k)).1
  have hαraw : α * rawZ Z J L k ≤ rawZ Z J L k + zBulkBound d J C₀ ε * (1 - α) := by
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have h2 := mul_le_mul_of_nonneg_left hlowL h1
    linarith
  unfold zPenalty
  linarith

/-- Template upper bound using the undoped (`k = 0`) block `(L, 0)`. -/
theorem rawZ_zero_template_upper (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hc : 0 ≤ C₀)
    (he : 0 ≤ ε) {L M m : ℕ}
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M)
    (hLr : 2 * Z.range < L) (hbig : L + 2 ≤ M) (hM : m ≤ torusSites d M) :
    rawZ Z J M m ≤
      rawZ Z J L 0 + zSurfCost d Z J C₀ ε / L +
        zPenalty d J C₀ ε *
          max (1 - (boxCount d.toNat L M : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat)
            (holeDensity d M m + (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat) := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  set q := min (boxCount d.toNat L M) ((torusSites d M - m) / torusSites d L) with hq_def
  have hqQ : q ≤ boxCount d.toNat L M := min_le_left _ _
  have hqk : q * 0 ≤ m := by simp
  have hqe : q * (torusSites d L - 0) ≤ torusSites d M - m := by
    rw [Nat.sub_zero]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans
      (Nat.div_mul_le_self (torusSites d M - m) (torusSites d L))
  refine (rawZ_repeat_upper_q hA hj hc hl hm hLr hbig (Nat.zero_le _) hM hqQ hqk hqe).trans ?_
  have hpen := zPenalty_nonneg d hj hc he
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hpen)
  rcases min_choice (boxCount d.toNat L M) ((torusSites d M - m) / torusSites d L) with hq | hq
  · rw [hq_def, hq]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    have hq_eq : q = (torusSites d M - m) / torusSites d L := hq_def.trans hq
    have hLN : 0 < torusSites d L := by
      unfold torusSites; exact pow_pos (NeZero.pos L) d.toNat
    have hlt : torusSites d M - m < torusSites d L * (q + 1) := by
      rw [hq_eq]
      exact Nat.lt_mul_div_succ (torusSites d M - m) hLN
    have hle_real : ((torusSites d M : ℝ) - (m : ℝ)) ≤
        ((q : ℝ) + 1) * (torusSites d L : ℝ) := by
      have hcast : (((torusSites d M - m : ℕ) : ℝ)) ≤
          ((torusSites d L * (q + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
      rw [Nat.cast_sub hM] at hcast
      push_cast at hcast
      linarith
    have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat :=
      pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) d.toNat
    have hdiv := div_le_div_of_nonneg_right hle_real hMpow.le
    unfold holeDensity torusSites at hdiv ⊢
    push_cast at hdiv ⊢
    rw [sub_div, div_self hMpow.ne', add_mul, one_mul, add_div] at hdiv
    linarith

/-- Template upper bound using an interior (`0 < k < L^d`) block `(L, k)`. -/
theorem rawZ_mid_template_upper (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hc : 0 ≤ C₀)
    (he : 0 ≤ ε) {L M k m : ℕ}
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M)
    (hLr : 2 * Z.range < L) (hbig : L + 2 ≤ M)
    (hk0 : 0 < k) (hk1 : k < torusSites d L) (hM : m ≤ torusSites d M) :
    rawZ Z J M m ≤
      rawZ Z J L k + zSurfCost d Z J C₀ ε / L +
        zPenalty d J C₀ ε *
          max (1 - (boxCount d.toNat L M : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat)
            (mismatch (holeDensity d M m) (holeDensity d L k) +
              (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat) := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  let q1 := m / k
  let q2 := (torusSites d M - m) / (torusSites d L - k)
  set q := min (boxCount d.toNat L M) (min q1 q2) with hq_def
  have hqQ : q ≤ boxCount d.toNat L M := min_le_left _ _
  have hqq1 : q ≤ q1 := (min_le_right _ _).trans (min_le_left _ _)
  have hqq2 : q ≤ q2 := (min_le_right _ _).trans (min_le_right _ _)
  have hqk : q * k ≤ m :=
    (Nat.mul_le_mul_right k hqq1).trans (Nat.div_mul_le_self m k)
  have hqe : q * (torusSites d L - k) ≤ torusSites d M - m :=
    (Nat.mul_le_mul_right _ hqq2).trans (Nat.div_mul_le_self _ _)
  refine (rawZ_repeat_upper_q hA hj hc hl hm hLr hbig hk1.le hM hqQ hqk hqe).trans ?_
  have hpen := zPenalty_nonneg d hj hc he
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hpen)
  have hLpow : (0 : ℝ) < (L : ℝ) ^ d.toNat := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) d.toNat
  have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) d.toNat
  rcases min_choice (boxCount d.toNat L M) (min q1 q2) with hq | hq
  · rw [hq_def, hq]
    exact le_max_left _ _
  · rcases min_choice q1 q2 with hmin | hmin
    · have hq_eq : q = q1 := (hq_def.trans hq).trans hmin
      refine le_trans ?_ (le_max_right _ _)
      have hlt : m < k * (q1 + 1) := Nat.lt_mul_div_succ m hk0
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
      have hle_q1 : (m : ℝ) / (k : ℝ) - 1 ≤ (q1 : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
        have hc' : (m : ℝ) ≤ ((k * (q1 + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
        push_cast at hc'
        linarith
      have hmul := mul_le_mul_of_nonneg_right hle_q1
        (show (0 : ℝ) ≤ (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat by positivity)
      rw [sub_mul, one_mul, ← mul_div_assoc ((q1 : ℝ))] at hmul
      have hrat : ((m : ℝ) / (k : ℝ)) * ((L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat) =
          holeDensity d M m / holeDensity d L k := by
        unfold holeDensity torusSites
        push_cast
        field_simp
      rw [hrat] at hmul
      rw [hq_eq]
      have hmis : 1 - holeDensity d M m / holeDensity d L k ≤
          mismatch (holeDensity d M m) (holeDensity d L k) := le_max_left _ _
      linarith
    · have hq_eq : q = q2 := (hq_def.trans hq).trans hmin
      refine le_trans ?_ (le_max_right _ _)
      have hsub_pos : 0 < torusSites d L - k := Nat.sub_pos_of_lt hk1
      have hlt : torusSites d M - m < (torusSites d L - k) * (q2 + 1) :=
        Nat.lt_mul_div_succ (torusSites d M - m) hsub_pos
      have hsub_rpos : (0 : ℝ) < ((torusSites d L - k : ℕ) : ℝ) :=
        Nat.cast_pos.mpr hsub_pos
      have hle_q2 : (((torusSites d M - m : ℕ) : ℝ)) /
          (((torusSites d L - k : ℕ) : ℝ)) - 1 ≤ (q2 : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hsub_rpos]
        have hc' : (((torusSites d M - m : ℕ) : ℝ)) ≤
            ((((torusSites d L - k) * (q2 + 1) : ℕ) : ℝ)) := by exact_mod_cast hlt.le
        rw [Nat.cast_mul] at hc'
        push_cast at hc'
        linarith
      have hmul := mul_le_mul_of_nonneg_right hle_q2
        (show (0 : ℝ) ≤ (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat by positivity)
      rw [sub_mul, one_mul, ← mul_div_assoc ((q2 : ℝ))] at hmul
      have hrat : ((((torusSites d M - m : ℕ) : ℝ)) / (((torusSites d L - k : ℕ) : ℝ))) *
          ((L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat) =
          (1 - holeDensity d M m) / (1 - holeDensity d L k) := by
        rw [Nat.cast_sub hM, Nat.cast_sub hk1.le]
        unfold holeDensity torusSites
        push_cast
        have h1L : (L : ℝ) ^ d.toNat - (k : ℝ) ≠ 0 := by
          have : (k : ℝ) < (L : ℝ) ^ d.toNat := by exact_mod_cast hk1
          linarith
        field_simp
      rw [hrat] at hmul
      rw [hq_eq]
      have hmis : 1 - (1 - holeDensity d M m) / (1 - holeDensity d L k) ≤
          mismatch (holeDensity d M m) (holeDensity d L k) := le_max_right _ _
      linarith

end SingleTemplate

/-! ### Convergence of `rawZ` in all three density regimes -/

def zeroTrialsZ {d : Dim} (Z : Perturbation d) (J C₀ ε : ℝ) : Set ℝ :=
  {r | ∃ L : ℕ, IsEvenTorusSize L ∧ 2 * Z.range < L ∧
    r = rawZ Z J L 0 + zSurfCost d Z J C₀ ε / L}

def e0Z {d : Dim} (Z : Perturbation d) (J C₀ ε : ℝ) : ℝ :=
  sInf (zeroTrialsZ Z J C₀ ε)

def midTrialsZ {d : Dim} (Z : Perturbation d) (J C₀ ε δ : ℝ) : Set ℝ :=
  {r | ∃ L k : ℕ, IsEvenTorusSize L ∧ 2 * Z.range < L ∧ 0 < k ∧ k < torusSites d L ∧
    r = rawZ Z J L k + zSurfCost d Z J C₀ ε / L +
      zPenalty d J C₀ ε * mismatch δ (holeDensity d L k)}

/-- Limiting ground energy per site of `Z.ham J` on `δ ∈ [0, 1]`. -/
def rawEZ {d : Dim} (Z : Perturbation d) (J C₀ ε δ : ℝ) : ℝ :=
  if δ ≤ 0 then e0Z Z J C₀ ε
  else if 1 ≤ δ then emptyDensity Z
  else sInf (midTrialsZ Z J C₀ ε δ)

section Convergence

variable {d : Dim} {Z : Perturbation d} {J C₀ ε : ℝ}

lemma zeroTrialsZ_nonempty (Z : Perturbation d) (J C₀ ε : ℝ) :
    (zeroTrialsZ Z J C₀ ε).Nonempty := by
  obtain ⟨n, hn⟩ := (side_top.eventually_gt_atTop (2 * Z.range)).exists
  exact ⟨_, side n, side_size n, hn, rfl⟩

lemma zeroTrialsZ_bddBelow (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    BddBelow (zeroTrialsZ Z J C₀ ε) := by
  refine ⟨-zBulkBound d J C₀ ε, ?_⟩
  rintro _ ⟨L, hl, hLr, rfl⟩
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  have h1 := (abs_le.mp (abs_rawZ_le hA hLr hl hj hc 0)).1
  have h2 : 0 ≤ zSurfCost d Z J C₀ ε / L :=
    div_nonneg (zSurfCost_nonneg d Z hj hc he) (Nat.cast_nonneg L)
  linarith

lemma tendsto_rawZ_zero_only (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) (M : ℕ → ℕ)
    (hm : ∀ n, IsEvenTorusSize (M n)) (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => rawZ Z J (M n) 0) atTop (𝓝 (e0Z Z J C₀ ε)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hMr : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hM
    have herr : Tendsto (fun n => zSurfCost d Z J C₀ ε / (M n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hMr
    filter_upwards [hM.eventually_gt_atTop (2 * Z.range),
      herr.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hMr_n hn
    have hlo : e0Z Z J C₀ ε ≤ rawZ Z J (M n) 0 + zSurfCost d Z J C₀ ε / (M n : ℝ) :=
      csInf_le (zeroTrialsZ_bddBelow hA hj hc he) ⟨M n, hm n, hMr_n, rfl⟩
    linarith
  · intro b hb
    obtain ⟨w, ⟨L, hl, hLr, hw'⟩, hwb⟩ :=
      exists_lt_of_csInf_lt (zeroTrialsZ_nonempty Z J C₀ ε) hb
    have hLp : 0 < L := by have := hl.1; omega
    have hrem : Tendsto (fun K : ℕ =>
        zPenalty d J C₀ ε *
          max (1 - (boxCount d.toNat L K : ℝ) * (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat)
            (0 + (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ =>
          1 - (boxCount d.toNat L K : ℝ) * (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat)
          atTop (𝓝 0) := by
        have hs := (tendsto_box_frac d hLp).const_sub (1 : ℝ)
        rwa [sub_self] at hs
      have h2 : Tendsto (fun K : ℕ => (0 : ℝ) + (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat)
          atTop (𝓝 0) := by
        simpa using tendsto_inv_vol d ((L : ℝ) ^ d.toNat)
      simpa using (h1.max h2).const_mul (zPenalty d J C₀ ε)
    have hev : ∀ᶠ K : ℕ in atTop,
        L + 2 ≤ K ∧
        zPenalty d J C₀ ε *
          max (1 - (boxCount d.toNat L K : ℝ) * (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat)
            (0 + (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat) < b - w :=
      (eventually_ge_atTop (L + 2)).and
        (hrem.eventually (gt_mem_nhds (sub_pos.mpr hwb)))
    filter_upwards [hM.eventually hev] with n ⟨hbig, hsmall⟩
    have hup := rawZ_zero_template_upper hA hj hc he hl (hm n) hLr hbig (Nat.zero_le _)
    simp only [holeDensity, Nat.cast_zero, zero_div] at hup
    rw [hw'] at hsmall
    linarith

lemma tendsto_rawZ_at_zero (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) (L h : ℕ → ℕ)
    (hle : ∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n))
    (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0)) :
    Tendsto (fun n => rawZ Z J (L n) (h n)) atTop (𝓝 (e0Z Z J C₀ ε)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have h0_lim := tendsto_rawZ_zero_only hA hj hc he L (fun n => (hle n).1) hL
    have hfill_err : Tendsto (fun n => zFillCost d J C₀ ε * holeDensity d (L n) (h n))
        atTop (𝓝 0) := by
      simpa using hd.const_mul (zFillCost d J C₀ ε)
    have hlow_lim : Tendsto (fun n =>
        rawZ Z J (L n) 0 - zFillCost d J C₀ ε * holeDensity d (L n) (h n))
        atTop (𝓝 (e0Z Z J C₀ ε)) := by
      simpa using h0_lim.sub hfill_err
    filter_upwards [hL.eventually_gt_atTop (2 * Z.range),
      hlow_lim.eventually (lt_mem_nhds ha)] with n hLr hgt
    let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    have hfill := rawZ_zero_le_add_fill hA hLr (hle n).1 hj hc (hle n).2
    linarith
  · intro b hb
    obtain ⟨w, ⟨M, hm, hMr, hw'⟩, hwb⟩ :=
      exists_lt_of_csInf_lt (zeroTrialsZ_nonempty Z J C₀ ε) hb
    have hMp : 0 < M := by have := hm.1; omega
    have h1 : Tendsto (fun n =>
        1 - (boxCount d.toNat M (L n) : ℝ) * (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
        atTop (𝓝 0) := by
      have hs := ((tendsto_box_frac d hMp).comp hL).const_sub (1 : ℝ)
      rwa [sub_self] at hs
    have h2 : Tendsto (fun n =>
        holeDensity d (L n) (h n) + (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero] using
        hd.add ((tendsto_inv_vol d ((M : ℝ) ^ d.toNat)).comp hL)
    have hrem : Tendsto (fun n =>
        zPenalty d J C₀ ε *
          max (1 - (boxCount d.toNat M (L n) : ℝ) * (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
            (holeDensity d (L n) (h n) + (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat))
        atTop (𝓝 0) := by
      have hm1 := (h1.max h2).const_mul (zPenalty d J C₀ ε)
      simpa only [Function.comp_apply, max_self, mul_zero] using hm1
    filter_upwards [hL.eventually_ge_atTop (M + 2),
      hrem.eventually (gt_mem_nhds (sub_pos.mpr hwb))] with n hbig hsmall
    have hup := rawZ_zero_template_upper hA hj hc he hm (hle n).1 hMr hbig (hle n).2
    rw [hw'] at hsmall
    linarith

lemma tendsto_rawZ_at_one (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hc : 0 ≤ C₀)
    (L h : ℕ → ℕ)
    (hle : ∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n))
    (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 1)) :
    Tendsto (fun n => rawZ Z J (L n) (h n)) atTop (𝓝 (emptyDensity Z)) := by
  have herr : Tendsto (fun n => zEmptySlope d J C₀ ε * (1 - holeDensity d (L n) (h n)))
      atTop (𝓝 0) := by
    have hs := (hd.const_sub (1 : ℝ)).const_mul (zEmptySlope d J C₀ ε)
    rwa [sub_self, mul_zero] at hs
  have hlo : Tendsto (fun n => emptyDensity Z -
      zEmptySlope d J C₀ ε * (1 - holeDensity d (L n) (h n)))
      atTop (𝓝 (emptyDensity Z)) := by
    simpa using tendsto_const_nhds.sub herr
  have hhi : Tendsto (fun n => emptyDensity Z +
      zEmptySlope d J C₀ ε * (1 - holeDensity d (L n) (h n)))
      atTop (𝓝 (emptyDensity Z)) := by
    simpa using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop (2 * Z.range)] with n hLr
    let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    have habs := (abs_le.mp (abs_rawZ_sub_emptyDensity_le hA hLr (hle n).1 hj hc (hle n).2)).1
    linarith
  · filter_upwards [hL.eventually_gt_atTop (2 * Z.range)] with n hLr
    let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    have habs := (abs_le.mp (abs_rawZ_sub_emptyDensity_le hA hLr (hle n).1 hj hc (hle n).2)).2
    linarith

lemma midTrialsZ_nonempty (Z : Perturbation d) (J C₀ ε δ : ℝ) :
    (midTrialsZ Z J C₀ ε δ).Nonempty := by
  obtain ⟨n, hn⟩ := (side_top.eventually_gt_atTop (2 * Z.range)).exists
  have h4 : 4 ≤ side n := (side_size n).1
  have h1lt : 1 < torusSites d (side n) := by
    unfold torusSites
    cases d <;> simp [Dim.toNat] <;> nlinarith
  exact ⟨_, side n, 1, side_size n, hn, zero_lt_one, h1lt, rfl⟩

lemma midTrialsZ_bddBelow (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) (δ : ℝ) :
    BddBelow (midTrialsZ Z J C₀ ε δ) := by
  refine ⟨-zBulkBound d J C₀ ε, ?_⟩
  rintro _ ⟨L, k, hl, hLr, hk0, hk1, rfl⟩
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  obtain ⟨hd0, hd1⟩ := holeDensity_pos_lt_one d hk0 hk1
  have h1 := (abs_le.mp (abs_rawZ_le hA hLr hl hj hc k)).1
  have h2 : 0 ≤ zSurfCost d Z J C₀ ε / L :=
    div_nonneg (zSurfCost_nonneg d Z hj hc he) (Nat.cast_nonneg L)
  have h3 : 0 ≤ zPenalty d J C₀ ε * mismatch δ (holeDensity d L k) :=
    mul_nonneg (zPenalty_nonneg d hj hc he) (mismatch_nonneg δ hd0 hd1)
  linarith

lemma tendsto_rawZ_at_mid (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (L h : ℕ → ℕ)
    (hle : ∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n))
    (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ)) :
    Tendsto (fun n => rawZ Z J (L n) (h n)) atTop (𝓝 (sInf (midTrialsZ Z J C₀ ε δ))) := by
  set E := sInf (midTrialsZ Z J C₀ ε δ)
  rw [tendsto_order]
  constructor
  · intro a ha
    have hLr_tend : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    have hsurf : Tendsto (fun n => zSurfCost d Z J C₀ ε / (L n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLr_tend
    have hmis1 : Tendsto (fun n => 1 - δ / holeDensity d (L n) (h n)) atTop (𝓝 0) := by
      have hq := (tendsto_const_nhds (x := δ)).div hd hδ0.ne'
      have hs := hq.const_sub (1 : ℝ)
      rwa [div_self hδ0.ne', sub_self] at hs
    have hmis2 : Tendsto (fun n => 1 - (1 - δ) / (1 - holeDensity d (L n) (h n)))
        atTop (𝓝 0) := by
      have h1d : (1 : ℝ) - δ ≠ 0 := (sub_pos.mpr hδ1).ne'
      have hq := (tendsto_const_nhds (x := 1 - δ)).div (hd.const_sub (1 : ℝ)) h1d
      have hs := hq.const_sub (1 : ℝ)
      rwa [div_self h1d, sub_self] at hs
    have herr : Tendsto (fun n =>
        zSurfCost d Z J C₀ ε / (L n : ℝ) +
          zPenalty d J C₀ ε * mismatch δ (holeDensity d (L n) (h n)))
        atTop (𝓝 0) := by
      have hm := (hmis1.max hmis2).const_mul (zPenalty d J C₀ ε)
      simpa only [mismatch, max_self, mul_zero, add_zero] using hsurf.add hm
    filter_upwards [hL.eventually_gt_atTop (2 * Z.range),
      hd.eventually (lt_mem_nhds hδ0), hd.eventually (gt_mem_nhds hδ1),
      herr.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hLr_n hpos hlt1 hsmall
    let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    have hN : (0 : ℝ) < (torusSites d (L n) : ℝ) := torusSites_pos d (L n)
    have hh0 : 0 < h n := by
      by_contra h0
      have hz : h n = 0 := by omega
      have : ¬(0 < holeDensity d (L n) (h n)) := by simp [holeDensity, hz]
      exact this hpos
    have hh1 : h n < torusSites d (L n) := by
      change (h n : ℝ) / (torusSites d (L n) : ℝ) < 1 at hlt1
      rw [div_lt_one hN] at hlt1
      exact_mod_cast hlt1
    have hlo : E ≤ rawZ Z J (L n) (h n) + zSurfCost d Z J C₀ ε / (L n : ℝ) +
        zPenalty d J C₀ ε * mismatch δ (holeDensity d (L n) (h n)) :=
      csInf_le (midTrialsZ_bddBelow hA hj hc he δ)
        ⟨L n, h n, (hle n).1, hLr_n, hh0, hh1, rfl⟩
    linarith
  · intro b hb
    obtain ⟨w, ⟨M, k, hm, hMr, hk0, hk1, hw'⟩, hwb⟩ :=
      exists_lt_of_csInf_lt (midTrialsZ_nonempty Z J C₀ ε δ) hb
    let _ : NeZero M := ⟨even_size_ne_zero hm⟩
    have hMp : 0 < M := by have := hm.1; omega
    obtain ⟨hy0, hy1⟩ := holeDensity_pos_lt_one d hk0 hk1
    set y := holeDensity d M k
    have h1 : Tendsto (fun n =>
        1 - (boxCount d.toNat M (L n) : ℝ) * (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
        atTop (𝓝 0) := by
      have hs := ((tendsto_box_frac d hMp).comp hL).const_sub (1 : ℝ)
      rwa [sub_self] at hs
    have hmis : Tendsto (fun n => mismatch (holeDensity d (L n) (h n)) y)
        atTop (𝓝 (mismatch δ y)) := by
      have ha1 : Tendsto (fun n => 1 - holeDensity d (L n) (h n) / y)
          atTop (𝓝 (1 - δ / y)) :=
        (hd.div_const y).const_sub (1 : ℝ)
      have ha2 : Tendsto (fun n => 1 - (1 - holeDensity d (L n) (h n)) / (1 - y))
          atTop (𝓝 (1 - (1 - δ) / (1 - y))) :=
        ((hd.const_sub (1 : ℝ)).div_const (1 - y)).const_sub (1 : ℝ)
      exact ha1.max ha2
    have h2 : Tendsto (fun n =>
        mismatch (holeDensity d (L n) (h n)) y + (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
        atTop (𝓝 (mismatch δ y)) := by
      simpa only [Function.comp_apply, add_zero] using
        hmis.add ((tendsto_inv_vol d ((M : ℝ) ^ d.toNat)).comp hL)
    have hrhs : Tendsto (fun n =>
        rawZ Z J M k + zSurfCost d Z J C₀ ε / M +
          zPenalty d J C₀ ε *
            max (1 - (boxCount d.toNat M (L n) : ℝ) * (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
              (mismatch (holeDensity d (L n) (h n)) y +
                (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat))
        atTop (𝓝 w) := by
      have hmax : max (0 : ℝ) (mismatch δ y) = mismatch δ y :=
        max_eq_right (mismatch_nonneg δ hy0 hy1)
      have hm1 := ((h1.max h2).const_mul (zPenalty d J C₀ ε)).const_add
        (rawZ Z J M k + zSurfCost d Z J C₀ ε / M)
      rw [hmax, ← hw'] at hm1
      exact hm1
    filter_upwards [hL.eventually_ge_atTop (M + 2),
      hrhs.eventually (gt_mem_nhds hwb)] with n hbig hlt
    have hup := rawZ_mid_template_upper hA hj hc he hm (hle n).1 hMr hbig hk0 hk1 (hle n).2
    exact hup.trans_lt hlt

/-- Full thermodynamic convergence of `rawZ Z J` on `δ ∈ [0, 1]`. -/
theorem hasLimit_rawZ (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    HasLimit d (rawZ Z J) (rawEZ Z J C₀ ε) := by
  intro δ hδ L h hle hL hd
  unfold rawEZ
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp only [le_refl, ite_true]
    exact tendsto_rawZ_at_zero hA hj hc he L h hle hL hd
  · rw [ite_eq_right (not_le.mpr hδ0)]
    rcases eq_or_lt_of_le hδ.2 with rfl | hδ1
    · simp only [le_refl, ite_true]
      exact tendsto_rawZ_at_one hA hj hc L h hle hL hd
    · rw [ite_eq_right (not_le.mpr hδ1)]
      exact tendsto_rawZ_at_mid hA hj hc he hδ0 hδ1 L h hle hL hd

end Convergence

/-! ### Continuity from `HasLimit` and convexity of `rawEZ` -/

section ContinuityAndConvexity

lemma local_uniform_of_hasLimit {d : Dim} {f : ℕ → ℕ → ℝ} {e : ℝ → ℝ}
    (ht : HasLimit d f e) {x η : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hη : 0 < η) :
    ∃ n : ℕ, ∀ L h : ℕ, IsEvenTorusSize L → h ≤ torusSites d L → n ≤ L →
      dist (holeDensity d L h) x < 1 / ((n : ℝ) + 1) →
      dist (f L h) (e x) < η := by
  by_contra! bad
  choose L h hsz hh hbig hdist hbad using bad
  have hl : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hn := ht x hx L h (fun n => ⟨hsz n, hh n⟩) hl hd
  obtain ⟨n, hn'⟩ := (Metric.tendsto_nhds.mp hn η hη).exists
  exact (hbad n).not_gt hn'

theorem continuousOn_of_hasLimit {d : Dim} {f : ℕ → ℕ → ℝ} {e : ℝ → ℝ}
    (ht : HasLimit d f e) : ContinuousOn e (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx η hη
  obtain ⟨n, hn⟩ := local_uniform_of_hasLimit ht hx (half_pos hη)
  let r := 1 / ((n : ℝ) + 1)
  refine ⟨r, by unfold r; positivity, ?_⟩
  intro y hy hyx
  have hlim_y := ht y hy side (rounded d y)
    (fun k => ⟨side_size k, rounded_le d hy k⟩) side_top (density_rounded d hy.1)
  have hlim := hlim_y.dist (tendsto_const_nhds (x := e x))
  have near := (density_rounded d hy.1).dist (tendsto_const_nhds (x := x))
  refine lt_of_le_of_lt ?_ (half_lt_self hη)
  refine le_of_tendsto hlim ?_
  filter_upwards [side_top.eventually_ge_atTop n, near.eventually (gt_mem_nhds hyx)]
    with k hk hnear
  exact (hn _ _ (side_size k) (rounded_le d hy k) hk hnear).le

variable {d : Dim} {Z : Perturbation d} {J C₀ ε : ℝ}

/-- Finite-side convex combination inequality for `rawEZ` at an interior mixed block density. -/
private lemma rawEZ_le_convex_block (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    {L h₁ h₂ : ℕ} (hl : IsEvenTorusSize L) (hLr : 2 * Z.range < L)
    (hh₁ : h₁ ≤ torusSites d L) (hh₂ : h₂ ≤ torusSites d L)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1)
    (hz0 : 0 < u * holeDensity d L h₁ + v * holeDensity d L h₂)
    (hz1 : u * holeDensity d L h₁ + v * holeDensity d L h₂ < 1) :
    rawEZ Z J C₀ ε (u * holeDensity d L h₁ + v * holeDensity d L h₂) ≤
      u * rawZ Z J L h₁ + v * rawZ Z J L h₂ + zSurfCost d Z J C₀ ε / L := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  have hLp : 0 < L := NeZero.pos L
  have hd_pos : 0 < d.toNat := by cases d <;> decide
  set zn := u * holeDensity d L h₁ + v * holeDensity d L h₂
  have hzn_mem : zn ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0.le, hz1.le⟩
  have ht := hasLimit_rawZ hA hj hc he
  -- Step 1: prove with slack `η ∈ (0, 1)` by taking `M = side l → ∞`
  have hslack : ∀ η : ℝ, 0 < η → η < 1 →
      rawEZ Z J C₀ ε zn ≤
        (1 - η) * u * rawZ Z J L h₁ + (1 - η) * v * rawZ Z J L h₂ +
          zSurfCost d Z J C₀ ε / L + zRestCost d J C₀ ε * η := by
    intro η hη0 hη1
    have h1η_pos : 0 < 1 - η := sub_pos.mpr hη1
    have hlim_lhs := ht zn hzn_mem side (rounded d zn)
      (fun l => ⟨side_size l, rounded_le d hzn_mem l⟩) side_top (density_rounded d hzn_mem.1)
    let q₁ : ℕ → ℕ := fun l => firstCount d.toNat L ((1 - η) * u) (side l)
    let q₂ : ℕ → ℕ := fun l => firstCount d.toNat L ((1 - η) * v) (side l)
    let α₁ : ℕ → ℝ := fun l => (q₁ l : ℝ) * (L : ℝ) ^ d.toNat / (side l : ℝ) ^ d.toNat
    let α₂ : ℕ → ℝ := fun l => (q₂ l : ℝ) * (L : ℝ) ^ d.toNat / (side l : ℝ) ^ d.toNat
    have hLpow_pos : (0 : ℝ) < (L : ℝ) ^ d.toNat := pow_pos (Nat.cast_pos.mpr hLp) d.toNat
    have hα₁_lim : Tendsto α₁ atTop (𝓝 ((1 - η) * u)) := by
      have hr := ((ratio_first hd_pos hLp (mul_nonneg h1η_pos.le hu.le)).comp side_top).mul_const
        ((L : ℝ) ^ d.toNat)
      rw [div_mul_cancel₀ _ hLpow_pos.ne'] at hr
      refine hr.congr fun l => ?_
      dsimp only [Function.comp_apply, α₁, q₁]
      ring
    have hα₂_lim : Tendsto α₂ atTop (𝓝 ((1 - η) * v)) := by
      have hr := ((ratio_first hd_pos hLp (mul_nonneg h1η_pos.le hv.le)).comp side_top).mul_const
        ((L : ℝ) ^ d.toNat)
      rw [div_mul_cancel₀ _ hLpow_pos.ne'] at hr
      refine hr.congr fun l => ?_
      dsimp only [Function.comp_apply, α₂, q₂]
      ring
    have hrem_lim : Tendsto (fun l => 1 - (α₁ l + α₂ l)) atTop (𝓝 η) := by
      have hs := (hα₁_lim.add hα₂_lim).const_sub (1 : ℝ)
      have heq_η : 1 - ((1 - η) * u + (1 - η) * v) = η := by nlinarith
      rwa [heq_η] at hs
    have hlim_rhs : Tendsto (fun l =>
        α₁ l * rawZ Z J L h₁ + α₂ l * rawZ Z J L h₂ +
          zSurfCost d Z J C₀ ε / L + zRestCost d J C₀ ε * (1 - (α₁ l + α₂ l)))
        atTop (𝓝 ((1 - η) * u * rawZ Z J L h₁ + (1 - η) * v * rawZ Z J L h₂ +
          zSurfCost d Z J C₀ ε / L + zRestCost d J C₀ ε * η)) :=
      (((hα₁_lim.mul_const _).add (hα₂_lim.mul_const _)).add_const _).add
        (hrem_lim.const_mul _)
    -- Eventually `q₁ l * h₁ + q₂ l * h₂ ≤ rounded d zn l`
    have hholes_lim : Tendsto (fun l =>
        α₁ l * holeDensity d L h₁ + α₂ l * holeDensity d L h₂)
        atTop (𝓝 ((1 - η) * zn)) := by
      have hc1 := (hα₁_lim.mul_const (holeDensity d L h₁)).add
        (hα₂_lim.mul_const (holeDensity d L h₂))
      have heq1 : (1 - η) * u * holeDensity d L h₁ + (1 - η) * v * holeDensity d L h₂ =
          (1 - η) * zn := by dsimp only [zn]; ring
      rwa [heq1] at hc1
    have hholes_diff : Tendsto (fun l =>
        holeDensity d (side l) (rounded d zn l) -
          (α₁ l * holeDensity d L h₁ + α₂ l * holeDensity d L h₂))
        atTop (𝓝 (η * zn)) := by
      have hd1 := (density_rounded d hzn_mem.1).sub hholes_lim
      have heq2 : zn - (1 - η) * zn = η * zn := by ring
      rwa [heq2] at hd1
    -- Eventually `q₁ l * (L^d - h₁) + q₂ l * (L^d - h₂) ≤ (side l)^d - rounded d zn l`
    have helec_lim : Tendsto (fun l =>
        α₁ l * (1 - holeDensity d L h₁) + α₂ l * (1 - holeDensity d L h₂))
        atTop (𝓝 ((1 - η) * (1 - zn))) := by
      have hc2 := (hα₁_lim.mul_const (1 - holeDensity d L h₁)).add
        (hα₂_lim.mul_const (1 - holeDensity d L h₂))
      have heq3 : (1 - η) * u * (1 - holeDensity d L h₁) +
          (1 - η) * v * (1 - holeDensity d L h₂) = (1 - η) * (1 - zn) := by
        dsimp only [zn]; nlinarith
      rwa [heq3] at hc2
    have helec_diff : Tendsto (fun l =>
        (1 - holeDensity d (side l) (rounded d zn l)) -
          (α₁ l * (1 - holeDensity d L h₁) + α₂ l * (1 - holeDensity d L h₂)))
        atTop (𝓝 (η * (1 - zn))) := by
      have hd2 := ((density_rounded d hzn_mem.1).const_sub (1 : ℝ)).sub helec_lim
      have heq4 : (1 - zn) - (1 - η) * (1 - zn) = η * (1 - zn) := by ring
      rwa [heq4] at hd2
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [side_top.eventually_ge_atTop (L + 2),
      hholes_diff.eventually (lt_mem_nhds (mul_pos hη0 hz0)),
      helec_diff.eventually (lt_mem_nhds (mul_pos hη0 (sub_pos.mpr hz1)))]
      with l hbig hhd hed
    let M := side l
    let m := rounded d zn l
    have hm_sz : IsEvenTorusSize M := side_size l
    let _ : NeZero M := ⟨even_size_ne_zero hm_sz⟩
    have hm_le : m ≤ torusSites d M := rounded_le d hzn_mem l
    have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ d.toNat :=
      pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) d.toNat
    have hqB : q₁ l + q₂ l ≤ boxCount d.toNat L M := by
      have hf1 : (q₁ l : ℝ) ≤ (1 - η) * u * (boxCount d.toNat L M : ℝ) :=
        Nat.floor_le (by positivity)
      have hf2 : (q₂ l : ℝ) ≤ (1 - η) * v * (boxCount d.toNat L M : ℝ) :=
        Nat.floor_le (by positivity)
      have hlin : (1 - η) * u * (boxCount d.toNat L M : ℝ) +
          (1 - η) * v * (boxCount d.toNat L M : ℝ) =
          (1 - η) * (boxCount d.toNat L M : ℝ) := by
        linear_combination (1 - η) * (boxCount d.toNat L M : ℝ) * huv
      have h1B : (1 - η) * (boxCount d.toNat L M : ℝ) ≤ (boxCount d.toNat L M : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)
      have hsum_le : ((q₁ l + q₂ l : ℕ) : ℝ) ≤ (boxCount d.toNat L M : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hsum_le
    have hside_pow_pos : (0 : ℝ) < (side l : ℝ) ^ d.toNat := hMpow_pos
    have hqh : q₁ l * h₁ + q₂ l * h₂ ≤ m := by
      have h1 : ((q₁ l * h₁ + q₂ l * h₂ : ℕ) : ℝ) / (M : ℝ) ^ d.toNat =
          α₁ l * holeDensity d L h₁ + α₂ l * holeDensity d L h₂ := by
        dsimp only [α₁, α₂, M]
        unfold holeDensity torusSites
        push_cast
        field_simp [hLpow_pos.ne', hside_pow_pos.ne']
      have h2 : (m : ℝ) / (M : ℝ) ^ d.toNat = holeDensity d M m := by
        unfold holeDensity torusSites; push_cast; rfl
      have hlt : ((q₁ l * h₁ + q₂ l * h₂ : ℕ) : ℝ) < (m : ℝ) := by
        have hsub_pos : ((q₁ l * h₁ + q₂ l * h₂ : ℕ) : ℝ) / (M : ℝ) ^ d.toNat <
            (m : ℝ) / (M : ℝ) ^ d.toNat := by
          rw [h1, h2]; linarith
        exact (div_lt_div_iff_of_pos_right hMpow_pos).mp hsub_pos
      exact_mod_cast hlt.le
    have hqe : q₁ l * (torusSites d L - h₁) + q₂ l * (torusSites d L - h₂) ≤
        torusSites d M - m := by
      have h1 : ((q₁ l * (torusSites d L - h₁) + q₂ l * (torusSites d L - h₂) : ℕ) : ℝ) /
          (M : ℝ) ^ d.toNat =
          α₁ l * (1 - holeDensity d L h₁) + α₂ l * (1 - holeDensity d L h₂) := by
        dsimp only [α₁, α₂, M]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hh₁, Nat.cast_sub hh₂]
        unfold holeDensity torusSites
        push_cast
        field_simp [hLpow_pos.ne', hside_pow_pos.ne']
      have h2 : ((torusSites d M - m : ℕ) : ℝ) / (M : ℝ) ^ d.toNat = 1 - holeDensity d M m := by
        rw [Nat.cast_sub hm_le]
        unfold holeDensity torusSites
        push_cast
        field_simp [hMpow_pos.ne']
      have hlt : ((q₁ l * (torusSites d L - h₁) + q₂ l * (torusSites d L - h₂) : ℕ) : ℝ) <
          ((torusSites d M - m : ℕ) : ℝ) := by
        have hsub_pos : ((q₁ l * (torusSites d L - h₁) + q₂ l * (torusSites d L - h₂) : ℕ) /
            (M : ℝ) ^ d.toNat) < ((torusSites d M - m : ℕ) : ℝ) / (M : ℝ) ^ d.toNat := by
          rw [h1, h2]; linarith
        exact (div_lt_div_iff_of_pos_right hMpow_pos).mp hsub_pos
      exact_mod_cast hlt.le
    exact rawZ_pack_two hA hj hc hl hm_sz hLr hbig hh₁ hh₂ hm_le hqB hqh hqe
  -- Step 2: send `η = 1 / (k + 2) → 0`
  let ηseq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  have hη_lim : Tendsto ηseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hη_rhs : Tendsto (fun k =>
      (1 - ηseq k) * u * rawZ Z J L h₁ + (1 - ηseq k) * v * rawZ Z J L h₂ +
        zSurfCost d Z J C₀ ε / L + zRestCost d J C₀ ε * ηseq k)
      atTop (𝓝 (u * rawZ Z J L h₁ + v * rawZ Z J L h₂ + zSurfCost d Z J C₀ ε / L)) := by
    have h1m : Tendsto (fun k => 1 - ηseq k) atTop (𝓝 1) := by
      simpa using hη_lim.const_sub (1 : ℝ)
    have hc_lim := (((h1m.mul_const u).mul_const (rawZ Z J L h₁)).add
      ((h1m.mul_const v).mul_const (rawZ Z J L h₂))).add_const (zSurfCost d Z J C₀ ε / L) |>.add
      (hη_lim.const_mul (zRestCost d J C₀ ε))
    simpa only [one_mul, mul_zero, add_zero] using hc_lim
  refine ge_of_tendsto hη_rhs (Eventually.of_forall fun k => ?_)
  have hk0 : 0 < ηseq k := by dsimp only [ηseq]; positivity
  have hk1 : ηseq k < 1 := by
    dsimp only [ηseq]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact hslack (ηseq k) hk0 hk1

/-- `rawEZ Z J C₀ ε` is convex on `[0, 1]`. -/
theorem convexOn_rawEZ (hA : Z.Admissible J C₀ ε) (hj : 0 < J)
    (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    ConvexOn ℝ (Set.Icc 0 1) (rawEZ Z J C₀ ε) := by
  have ht := hasLimit_rawZ hA hj hc he
  have hcont := continuousOn_of_hasLimit ht
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simp
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hu1 : u = 1 := by linarith
    subst hu1; simp
  by_cases hxy : x = y
  · subst hxy
    have h1 : u * x + v * x = x := by linear_combination x * huv
    have h2 : u * rawEZ Z J C₀ ε x + v * rawEZ Z J C₀ ε x = rawEZ Z J C₀ ε x := by
      linear_combination rawEZ Z J C₀ ε x * huv
    rw [h1, h2]
  set z := u * x + v * y
  have hz_pos : 0 < z := by
    have hxy0 : 0 < x ∨ 0 < y := by
      by_contra h; push Not at h
      exact hxy (by linarith [hx.1, hy.1, h.1, h.2])
    rcases hxy0 with hx0 | hy0
    · dsimp only [z]; nlinarith [hy.1]
    · dsimp only [z]; nlinarith [hx.1]
  have hz_lt1 : z < 1 := by
    have hxy1 : x < 1 ∨ y < 1 := by
      by_contra h; push Not at h
      exact hxy (by linarith [hx.2, hy.2, h.1, h.2])
    rcases hxy1 with hx1 | hy1
    · dsimp only [z]; nlinarith [hy.2]
    · dsimp only [z]; nlinarith [hx.2]
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz_pos.le, hz_lt1.le⟩
  let zseq : ℕ → ℝ := fun n =>
    u * holeDensity d (side n) (rounded d x n) + v * holeDensity d (side n) (rounded d y n)
  have hzseq_mem : ∀ n, zseq n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    let _ : NeZero (side n) := ⟨even_size_ne_zero (side_size n)⟩
    have hN := torusSites_pos d (side n)
    have hdx0 : 0 ≤ holeDensity d (side n) (rounded d x n) := by unfold holeDensity; positivity
    have hdx1 : holeDensity d (side n) (rounded d x n) ≤ 1 :=
      (div_le_one hN).mpr (by exact_mod_cast rounded_le d hx n)
    have hdy0 : 0 ≤ holeDensity d (side n) (rounded d y n) := by unfold holeDensity; positivity
    have hdy1 : holeDensity d (side n) (rounded d y n) ≤ 1 :=
      (div_le_one hN).mpr (by exact_mod_cast rounded_le d hy n)
    exact ⟨by dsimp only [zseq]; nlinarith, by dsimp only [zseq]; nlinarith⟩
  have hzseq_lim : Tendsto zseq atTop (𝓝 z) :=
    ((density_rounded d hx.1).const_mul u).add ((density_rounded d hy.1).const_mul v)
  have hraw_zseq : Tendsto (fun n => rawEZ Z J C₀ ε (zseq n)) atTop (𝓝 (rawEZ Z J C₀ ε z)) :=
    (hcont z hz_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzseq_lim
        (Eventually.of_forall hzseq_mem))
  have hlim_x := ht x hx side (rounded d x)
    (fun n => ⟨side_size n, rounded_le d hx n⟩) side_top (density_rounded d hx.1)
  have hlim_y := ht y hy side (rounded d y)
    (fun n => ⟨side_size n, rounded_le d hy n⟩) side_top (density_rounded d hy.1)
  have hsurf_lim : Tendsto (fun n => zSurfCost d Z J C₀ ε / (side n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp side_top)
  have hrhs_lim : Tendsto (fun n =>
      u * rawZ Z J (side n) (rounded d x n) + v * rawZ Z J (side n) (rounded d y n) +
        zSurfCost d Z J C₀ ε / (side n : ℝ))
      atTop (𝓝 (u * rawEZ Z J C₀ ε x + v * rawEZ Z J C₀ ε y)) := by
    simpa only [add_zero] using ((hlim_x.const_mul u).add (hlim_y.const_mul v)).add hsurf_lim
  refine le_of_tendsto_of_tendsto hraw_zseq hrhs_lim ?_
  filter_upwards [side_top.eventually_gt_atTop (2 * Z.range),
    hzseq_lim.eventually (lt_mem_nhds hz_pos),
    hzseq_lim.eventually (gt_mem_nhds hz_lt1)] with n hLr hzn0 hzn1
  exact rawEZ_le_convex_block hA hj hc he (side_size n) hLr
    (rounded_le d hx n) (rounded_le d hy n) hu_pos hv_pos huv hzn0 hzn1

end ContinuityAndConvexity

/-! ### Main Theorem: `ThermoZ d` -/

/-- Limiting excess energy per site of `Z.ham J`. -/
def excessEZ {d : Dim} (Z : Perturbation d) (J C₀ ε δ : ℝ) : ℝ :=
  rawEZ Z J C₀ ε δ - rawEZ Z J C₀ ε 0 + 2 * d.toReal * δ

/-- Thermodynamic background theorem for `Theorem 1.4`: every admissible finite-range
perturbation `Z` has a canonical thermodynamic excess-energy limit `e : ℝ → ℝ` along all
even-torus sequences, and `e` is convex on `[0, 1]`. -/
theorem thermoZ_proof (d : Dim) : ThermoZ d := by
  intro J C₀ ε hj hc he Z hA
  refine ⟨excessEZ Z J C₀ ε, ?_, ?_⟩
  · have hraw := hasLimit_rawZ hA hj hc he.le
    intro δ hδ L h hle hL hd
    have h1 := hraw δ hδ L h hle hL hd
    have h0 := hraw 0 ⟨le_rfl, zero_le_one⟩ L (fun _ => 0)
      (fun n => ⟨(hle n).1, Nat.zero_le _⟩) hL
      (by simp only [holeDensity, Nat.cast_zero, zero_div]; exact tendsto_const_nhds)
    have hlin := hd.const_mul (2 * d.toReal)
    have hcomb := (h1.sub h0).add hlin
    refine hcomb.congr' (Eventually.of_forall fun n => ?_)
    let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    dsimp only
    exact (excess_eq_rawZ Z J (L n) (h n)).symm
  · have hcv := convexOn_rawEZ hA hj hc he.le
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy u v hu hv huv
    have hraw_ineq := hcv.2 hx hy hu hv huv
    simp only [smul_eq_mul, excessEZ] at hraw_ineq ⊢
    have hid : u * (rawEZ Z J C₀ ε x - rawEZ Z J C₀ ε 0 + 2 * d.toReal * x) +
        v * (rawEZ Z J C₀ ε y - rawEZ Z J C₀ ε 0 + 2 * d.toReal * y) =
        (u * rawEZ Z J C₀ ε x + v * rawEZ Z J C₀ ε y) -
          rawEZ Z J C₀ ε 0 + 2 * d.toReal * (u * x + v * y) := by
      linear_combination -rawEZ Z J C₀ ε 0 * huv
    linarith

end FixedU
