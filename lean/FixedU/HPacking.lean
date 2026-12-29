-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HOpenCube
public import WeakExchange.Ratios
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys WeakExchange
open scoped BigOperators

/-- Centered Hubbard ground energy per site on `(ℤ / Lℤ)^d` with `h` holes (`L^d - h` electrons). -/
def rawHub (d : Dim) (U : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    eHub (torusGraph d.toNat L) U (torusSites d L - h) / (torusSites d L : ℝ)

lemma rawHub_eq (d : Dim) (U : ℝ) (L h : ℕ) [NeZero L] :
    rawHub d U L h =
      eHub (torusGraph d.toNat L) U (torusSites d L - h) / (torusSites d L : ℝ) := by
  simp only [rawHub, dite_eq_right (NeZero.ne L)]

lemma hubExcess_eq_rawHub (d : Dim) (U : ℝ) (L h : ℕ) [NeZero L] :
    hubExcess d U L h =
      rawHub d U L h - rawHub d U L 0 - (U / 2 - 2 * d.toReal) * holeDensity d L h := by
  simp only [hubExcess, rawHub, dite_eq_right (NeZero.ne L), torusX, excessX,
    torusE_eq, Nat.sub_zero, holeDensity]
  ring

lemma torusSites_pos_real (d : Dim) {L : ℕ} [NeZero L] :
    (0 : ℝ) < (torusSites d L : ℝ) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  unfold torusSites
  push_cast
  exact pow_pos hL d.toNat

lemma rawHub_lower (d : Dim) {U : ℝ} (hU : 0 ≤ U) {L : ℕ} [NeZero L] (h : ℕ) :
    -(2 * (d.toNat : ℝ)) ≤ rawHub d U L h := by
  have hN : (0 : ℝ) < (torusSites d L : ℝ) := torusSites_pos_real d
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := card_site d.toNat L
  have hn : torusSites d L - h ≤ 2 * Fintype.card (Site d.toNat L) := by
    rw [hcard]; omega
  have hlo := eHub_lower_elec (torus_degLe d.toNat L) hU hn
  have hsub : ((torusSites d L - h : ℕ) : ℝ) ≤ (torusSites d L : ℝ) := by
    exact_mod_cast Nat.sub_le (torusSites d L) h
  have hmul : (((2 * d.toNat : ℕ) : ℝ) * ((torusSites d L - h : ℕ) : ℝ)) ≤
      2 * (d.toNat : ℝ) * (torusSites d L : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  rw [rawHub_eq, le_div_iff₀ hN]
  linarith

lemma rawHub_le_endpoint (d : Dim) (U : ℝ) {L h : ℕ} [NeZero L] (hh : h ≤ torusSites d L) :
    rawHub d U L h ≤ U / 2 * holeDensity d L h := by
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := card_site d.toNat L
  have hn : torusSites d L - h ≤ Fintype.card (Site d.toNat L) := by rw [hcard]; omega
  have hup := eHub_le_half_U_sub (torusGraph d.toNat L) U hn
  rw [hcard, Nat.sub_sub_self hh] at hup
  rw [rawHub_eq, holeDensity, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hup (Nat.cast_nonneg _)

lemma rawHub_ge_endpoint (d : Dim) {U : ℝ} (hU : 0 ≤ U) {L h : ℕ} [NeZero L]
    (hh : h ≤ torusSites d L) :
    U / 2 * holeDensity d L h - 2 * (d.toNat : ℝ) * (1 - holeDensity d L h) ≤
      rawHub d U L h := by
  have hN : (0 : ℝ) < (torusSites d L : ℝ) := torusSites_pos_real d
  have hcard : Fintype.card (Site d.toNat L) = torusSites d L := card_site d.toNat L
  have hn : torusSites d L - h ≤ Fintype.card (Site d.toNat L) := by rw [hcard]; omega
  have hlo := eHub_lower_few_elec (torus_degLe d.toNat L) hU hn
  rw [hcard, Nat.sub_sub_self hh] at hlo
  rw [rawHub_eq, le_div_iff₀ hN]
  have heq : (U / 2 * holeDensity d L h - 2 * (d.toNat : ℝ) * (1 - holeDensity d L h)) *
      (torusSites d L : ℝ) =
      U / 2 * (h : ℝ) - ((2 * d.toNat : ℕ) : ℝ) * ((torusSites d L - h : ℕ) : ℝ) := by
    unfold holeDensity
    rw [Nat.cast_sub hh]
    push_cast
    field_simp
  rw [heq]
  exact hlo

lemma two_blockSurface_div_le (d L : ℕ) [NeZero L] :
    2 * blockSurface d L / (L : ℝ) ^ d ≤ 4 * (d : ℝ) / L := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hpow : (0 : ℝ) < (L : ℝ) ^ d := pow_pos hL d
  rw [div_le_div_iff₀ hpow hL]
  have hb := blockSurface_bound d L
  linarith

lemma card_biUnion_tiles {d L M : ℕ} [NeZero M] (h2 : 2 ≤ L) (hm : L + 2 ≤ M)
    (I : Finset (Tiles d L M)) :
    (I.biUnion (tile (d := d) (L := L) (M := M))).card = I.card * L ^ d ∧
      I.card * L ^ d ≤ M ^ d := by
  have hdisj : (I : Set (Tiles d L M)).PairwiseDisjoint (tile (d := d) (L := L) (M := M)) :=
    fun i _ j _ hij => tiles_disjoint d h2 (Set.mem_univ i) (Set.mem_univ j) hij
  have hcb : (I.biUnion (tile (d := d) (L := L) (M := M))).card = I.card * L ^ d := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun i _ => tile_card h2 hm i,
      Finset.sum_const, smul_eq_mul]
  have hle : (I.biUnion (tile (d := d) (L := L) (M := M))).card ≤ M ^ d := by
    refine (Finset.card_le_univ _).trans ?_
    rw [card_site]
  exact ⟨hcb, hcb ▸ hle⟩

/-- Repeating `q` copies of an `L`-block with `k` holes inside an `M`-torus with `m` holes,
filling the remaining sites with a fixed-electron-number single basis configuration. -/
theorem rawHub_repeat_upper_q (d : Dim) {U : ℝ} (hU : 0 ≤ U) {L M k m q : ℕ}
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M) (hbig : L + 2 ≤ M)
    (hk : k ≤ torusSites d L) (hM : m ≤ torusSites d M)
    (hqQ : q ≤ boxCount d.toNat L M)
    (hqk : q * k ≤ m)
    (hqe : q * (torusSites d L - k) ≤ torusSites d M - m) :
    rawHub d U M m ≤
      rawHub d U L k + 4 * (d.toNat : ℝ) / L +
        (2 * (d.toNat : ℝ) + U / 2) *
          (1 - (q : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat) := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  have h2 : 2 ≤ L := by have := hl.1; omega
  have hcardT : Fintype.card (Tiles d.toNat L M) = boxCount d.toNat L M := by
    simp [Tiles, boxCount]
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Tiles d.toNat L M))) (n := q)
    (by rw [Finset.card_univ, hcardT]; exact hqQ)
  let S := tile (d := d.toNat) (L := L) (M := M)
  obtain ⟨hbi_card, hqLM⟩ := card_biUnion_tiles h2 hbig A
  rw [hA] at hbi_card hqLM
  let Rset : Finset (Site d.toNat M) := Finset.univ \ A.biUnion S
  have hR_card : Rset.card = M ^ d.toNat - q * L ^ d.toNat := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_site, hbi_card]
  change k ≤ L ^ d.toNat at hk
  change m ≤ M ^ d.toNat at hM
  change q * (L ^ d.toNat - k) ≤ M ^ d.toNat - m at hqe
  let r : ℕ := (M ^ d.toNat - m) - q * (L ^ d.toNat - k)
  have hr_sum : (∑ _i ∈ A, (L ^ d.toNat - k)) + r = M ^ d.toNat - m := by
    rw [Finset.sum_const, hA, smul_eq_mul]
    exact Nat.add_sub_of_le hqe
  have hmul_split : q * (L ^ d.toNat - k) + q * k = q * L ^ d.toNat := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk]
  have hr_le : r ≤ Rset.card := by
    rw [hR_card]
    dsimp only [r]
    omega
  have hr_le2 : r ≤ 2 * (Finset.univ \ A.biUnion S).card :=
    hr_le.trans (Nat.le_mul_of_pos_left _ two_pos)
  have hdisj : (A : Set (Tiles d.toNat L M)).PairwiseDisjoint S :=
    fun i _ j _ hij => tiles_disjoint d.toNat h2 (Set.mem_univ i) (Set.mem_univ j) hij
  have hpack := (pack_hub_with_rest (torusGraph d.toNat M) U S (fun _ => L ^ d.toNat - k) A hdisj
    (fun i _ => by rw [tile_card h2 hbig i]; omega) Finset.univ (fun _ _ => Finset.subset_univ _)
    hr_le2).2
  rw [partH_univ, hr_sum] at hpack
  have htiles_le : ∑ i ∈ A, partH (torusGraph d.toNat M) U (S i) (L ^ d.toNat - k) ≤
      (q : ℝ) * (eHub (torusGraph d.toNat L) U (L ^ d.toNat - k) + 2 * blockSurface d.toNat L) := by
    calc ∑ i ∈ A, partH (torusGraph d.toNat M) U (S i) (L ^ d.toNat - k)
        ≤ ∑ _i ∈ A, (eHub (torusGraph d.toNat L) U (L ^ d.toNat - k) +
            2 * blockSurface d.toNat L) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [tile_partH h2 hbig i U (L ^ d.toNat - k)]
          have hob := (abs_le.mp
            (abs_openCubeHub_sub_le d.toNat L U (n := L ^ d.toNat - k) (by omega))).2
          linarith
      _ = (q : ℝ) * (eHub (torusGraph d.toNat L) U (L ^ d.toNat - k) +
            2 * blockSurface d.toNat L) := by
          rw [Finset.sum_const, hA, nsmul_eq_mul]
  have hrest_le : partH (torusGraph d.toNat M) U Rset r ≤
      U / 2 * ((M : ℝ) ^ d.toNat - (q : ℝ) * (L : ℝ) ^ d.toNat) := by
    have h1 := partH_le_half_U_sub (torusGraph d.toNat M) U Rset hr_le
    have h2 : ((Rset.card - r : ℕ) : ℝ) ≤ (Rset.card : ℝ) := by
      exact_mod_cast Nat.sub_le Rset.card r
    have h3 : (Rset.card : ℝ) = (M : ℝ) ^ d.toNat - (q : ℝ) * (L : ℝ) ^ d.toNat := by
      rw [hR_card, Nat.cast_sub hqLM]
      push_cast
      rfl
    refine h1.trans ?_
    rw [← h3]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  have htot : eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) ≤
      (q : ℝ) * (eHub (torusGraph d.toNat L) U (L ^ d.toNat - k) + 2 * blockSurface d.toNat L) +
        U / 2 * ((M : ℝ) ^ d.toNat - (q : ℝ) * (L : ℝ) ^ d.toNat) :=
    hpack.trans (add_le_add htiles_le hrest_le)
  have hLpow : (0 : ℝ) < (L : ℝ) ^ d.toNat := pow_pos (Nat.cast_pos.mpr (NeZero.pos L)) d.toNat
  have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) d.toNat
  set α : ℝ := (q : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hMpow]
    exact_mod_cast hqLM
  have hdiv := div_le_div_of_nonneg_right htot hMpow.le
  have hrawM : rawHub d U M m =
      eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) / (M : ℝ) ^ d.toNat := by
    rw [rawHub_eq]; unfold torusSites; push_cast; rfl
  have hrawL : rawHub d U L k =
      eHub (torusGraph d.toNat L) U (L ^ d.toNat - k) / (L : ℝ) ^ d.toNat := by
    rw [rawHub_eq]; unfold torusSites; push_cast; rfl
  have hrewrite :
      ((q : ℝ) * (eHub (torusGraph d.toNat L) U (L ^ d.toNat - k) + 2 * blockSurface d.toNat L) +
        U / 2 * ((M : ℝ) ^ d.toNat - (q : ℝ) * (L : ℝ) ^ d.toNat)) / (M : ℝ) ^ d.toNat =
      α * (rawHub d U L k + 2 * blockSurface d.toNat L / (L : ℝ) ^ d.toNat) + U / 2 * (1 - α) := by
    rw [hrawL]
    dsimp only [α]
    field_simp
  rw [← hrawM, hrewrite] at hdiv
  have hsurf : α * (2 * blockSurface d.toNat L / (L : ℝ) ^ d.toNat) ≤ 4 * (d.toNat : ℝ) / L := by
    have hbs0 : 0 ≤ 2 * blockSurface d.toNat L / (L : ℝ) ^ d.toNat := by
      unfold blockSurface; positivity
    exact (mul_le_of_le_one_left hbs0 hα1).trans (two_blockSurface_div_le d.toNat L)
  have hlowL : -(2 * (d.toNat : ℝ)) ≤ rawHub d U L k := rawHub_lower d hU k
  have hαraw : α * rawHub d U L k ≤ rawHub d U L k + 2 * (d.toNat : ℝ) * (1 - α) := by
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have h2 : (1 - α) * (-(2 * (d.toNat : ℝ))) ≤ (1 - α) * rawHub d U L k :=
      mul_le_mul_of_nonneg_left hlowL h1
    linarith
  linarith

/-- Density-mismatch penalty at an interior block density `y ∈ (0, 1)`. -/
def mismatch (x y : ℝ) : ℝ :=
  max (1 - x / y) (1 - (1 - x) / (1 - y))

lemma mismatch_nonneg (x : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    0 ≤ mismatch x y := by
  unfold mismatch
  rcases le_total x y with hxy | hyx
  · refine le_trans ?_ (le_max_left _ _)
    have : x / y ≤ 1 := (div_le_one hy0).mpr hxy
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have h1y : 0 < 1 - y := sub_pos.mpr hy1
    have : (1 - x) / (1 - y) ≤ 1 := (div_le_one h1y).mpr (by linarith)
    linarith

/-- Template upper bound using the undoped (`k = 0`) block `(L, 0)`. -/
theorem rawHub_zero_template_upper (d : Dim) {U : ℝ} (hU : 0 ≤ U) {L M m : ℕ}
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M) (hbig : L + 2 ≤ M)
    (hM : m ≤ torusSites d M) :
    rawHub d U M m ≤
      rawHub d U L 0 + 4 * (d.toNat : ℝ) / L +
        (2 * (d.toNat : ℝ) + U / 2) *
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
  refine (rawHub_repeat_upper_q d hU hl hm hbig (Nat.zero_le _) hM hqQ hqk hqe).trans ?_
  gcongr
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
theorem rawHub_mid_template_upper (d : Dim) {U : ℝ} (hU : 0 ≤ U) {L M k m : ℕ}
    (hl : IsEvenTorusSize L) (hm : IsEvenTorusSize M) (hbig : L + 2 ≤ M)
    (hk0 : 0 < k) (hk1 : k < torusSites d L) (hM : m ≤ torusSites d M) :
    rawHub d U M m ≤
      rawHub d U L k + 4 * (d.toNat : ℝ) / L +
        (2 * (d.toNat : ℝ) + U / 2) *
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
  refine (rawHub_repeat_upper_q d hU hl hm hbig hk1.le hM hqQ hqk hqe).trans ?_
  gcongr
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
        have hc : (m : ℝ) ≤ ((k * (q1 + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
        push_cast at hc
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
        have hc : (((torusSites d M - m : ℕ) : ℝ)) ≤
            ((((torusSites d L - k) * (q2 + 1) : ℕ) : ℝ)) := by exact_mod_cast hlt.le
        rw [Nat.cast_mul] at hc
        push_cast at hc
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

/-! ### Undoped limit `e0` and the particle-hole lower bound -/

def zeroTrials (d : Dim) (U : ℝ) : Set ℝ :=
  {r | ∃ L : ℕ, IsEvenTorusSize L ∧ r = rawHub d U L 0 + 4 * (d.toNat : ℝ) / L}

def e0 (d : Dim) (U : ℝ) : ℝ := sInf (zeroTrials d U)

lemma zeroTrials_nonempty (d : Dim) (U : ℝ) : (zeroTrials d U).Nonempty :=
  ⟨_, side 0, side_size 0, rfl⟩

lemma zeroTrials_bddBelow (d : Dim) {U : ℝ} (hU : 0 ≤ U) : BddBelow (zeroTrials d U) := by
  refine ⟨-(2 * (d.toNat : ℝ)), ?_⟩
  rintro _ ⟨L, hl, rfl⟩
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  have h1 := rawHub_lower d hU (L := L) 0
  have h2 : (0 : ℝ) ≤ 4 * (d.toNat : ℝ) / L := by positivity
  linarith

lemma tendsto_box_frac (d : Dim) {L : ℕ} (hl : 0 < L) :
    Tendsto (fun M : ℕ => (boxCount d.toNat L M : ℝ) * (L : ℝ) ^ d.toNat / (M : ℝ) ^ d.toNat)
      atTop (𝓝 1) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr hl
  have hpow : (L : ℝ) ^ d.toNat ≠ 0 := (pow_pos hL d.toNat).ne'
  have h1 := (ratio_boxes d.toNat hl).mul_const ((L : ℝ) ^ d.toNat)
  rw [one_div_mul_cancel hpow] at h1
  refine h1.congr fun M => ?_
  ring

lemma tendsto_inv_vol (d : Dim) (c : ℝ) :
    Tendsto (fun M : ℕ => c / (M : ℝ) ^ d.toNat) atTop (𝓝 0) := by
  have hd : d.toNat ≠ 0 := by cases d <;> decide
  have hvol : Tendsto (fun M : ℕ => (M : ℝ) ^ d.toNat) atTop atTop :=
    (tendsto_pow_atTop hd).comp tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop hvol

lemma tendsto_rawHub_zero_only (d : Dim) {U : ℝ} (hU : 0 ≤ U) (M : ℕ → ℕ)
    (hm : ∀ n, IsEvenTorusSize (M n)) (hM : Tendsto M atTop atTop) :
    Tendsto (fun n => rawHub d U (M n) 0) atTop (𝓝 (e0 d U)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hMr : Tendsto (fun n => (M n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hM
    have herr : Tendsto (fun n => 4 * (d.toNat : ℝ) / (M n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hMr
    filter_upwards [herr.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
    have hlo : e0 d U ≤ rawHub d U (M n) 0 + 4 * (d.toNat : ℝ) / (M n : ℝ) :=
      csInf_le (zeroTrials_bddBelow d hU) ⟨M n, hm n, rfl⟩
    linarith
  · intro b hb
    obtain ⟨w, ⟨L, hl, hw'⟩, hwb⟩ := exists_lt_of_csInf_lt (zeroTrials_nonempty d U) hb
    have hLp : 0 < L := by have := hl.1; omega
    have hrem : Tendsto (fun K : ℕ =>
        (2 * (d.toNat : ℝ) + U / 2) *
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
      simpa using (h1.max h2).const_mul (2 * (d.toNat : ℝ) + U / 2)
    have hev : ∀ᶠ K : ℕ in atTop,
        L + 2 ≤ K ∧
        (2 * (d.toNat : ℝ) + U / 2) *
          max (1 - (boxCount d.toNat L K : ℝ) * (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat)
            (0 + (L : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat) < b - w :=
      (eventually_ge_atTop (L + 2)).and
        (hrem.eventually (gt_mem_nhds (sub_pos.mpr hwb)))
    filter_upwards [hM.eventually hev] with n ⟨hbig, hsmall⟩
    have hup := rawHub_zero_template_upper d hU hl (hm n) hbig (Nat.zero_le _)
    simp only [holeDensity, Nat.cast_zero, zero_div] at hup
    rw [hw'] at hsmall
    linarith

/-- Particle-hole paired packing: combining equal numbers of `(M^d - m)`-electron and
`(M^d + m)`-electron `M`-cubes inside a large even torus reaches exact half-filling. -/
theorem e0_le_rawHub (d : Dim) {U : ℝ} (hU : 0 ≤ U) {M m : ℕ}
    (hm : IsEvenTorusSize M) (hM : m ≤ torusSites d M) :
    e0 d U ≤ rawHub d U M m + 4 * (d.toNat : ℝ) / M := by
  let _ : NeZero M := ⟨even_size_ne_zero hm⟩
  have h2 : 2 ≤ M := by have := hm.1; omega
  have hMp : 0 < M := by omega
  have hfin : ∀ L' : ℕ, IsEvenTorusSize L' → M + 2 ≤ L' →
      rawHub d U L' 0 ≤
        (((2 * (boxCount d.toNat M L' / 2) : ℕ) : ℝ) *
            (M : ℝ) ^ d.toNat / (L' : ℝ) ^ d.toNat) *
          (rawHub d U M m + 4 * (d.toNat : ℝ) / M) := by
    intro L' hL' hbig
    let _ : NeZero L' := ⟨even_size_ne_zero hL'⟩
    let B := boxCount d.toNat M L'
    let bp := B / 2
    have hcardT : Fintype.card (Tiles d.toNat M L') = B := by simp [Tiles, B, boxCount]
    obtain ⟨A1, -, hA1⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Tiles d.toNat M L'))) (n := bp)
      (by rw [Finset.card_univ, hcardT]; omega)
    obtain ⟨A2, hA2_sub, hA2⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ \ A1 : Finset (Tiles d.toNat M L'))) (n := bp)
      (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            hcardT, hA1]; omega)
    have hdisj12 : Disjoint A1 A2 :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => (Finset.mem_sdiff.mp (hA2_sub hi2)).2 hi1
    let I := A1 ∪ A2
    have hI_card : I.card = 2 * bp := by
      rw [Finset.card_union_of_disjoint hdisj12, hA1, hA2]; omega
    let S := tile (d := d.toNat) (L := M) (M := L')
    obtain ⟨hbi_card, hILM⟩ := card_biUnion_tiles h2 hbig I
    rw [hI_card] at hbi_card hILM
    let Rset : Finset (Site d.toNat L') := Finset.univ \ I.biUnion S
    have hR_card : Rset.card = L' ^ d.toNat - 2 * bp * M ^ d.toNat := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        card_site, hbi_card]
    change m ≤ M ^ d.toNat at hM
    let nelec : Tiles d.toNat M L' → ℕ :=
      fun i => if i ∈ A1 then M ^ d.toNat - m else M ^ d.toNat + m
    have hsum_nelec : ∑ i ∈ I, nelec i = 2 * bp * M ^ d.toNat := by
      rw [Finset.sum_union hdisj12]
      have hs1 : ∑ i ∈ A1, nelec i = bp * (M ^ d.toNat - m) := by
        rw [Finset.sum_congr rfl fun i hi => ite_eq_left hi,
          Finset.sum_const, hA1, smul_eq_mul]
      have hs2 : ∑ i ∈ A2, nelec i = bp * (M ^ d.toNat + m) := by
        rw [Finset.sum_congr rfl fun i hi =>
          ite_eq_right (Finset.disjoint_right.mp hdisj12 hi),
          Finset.sum_const, hA2, smul_eq_mul]
      rw [hs1, hs2, ← Nat.mul_add]
      have hadd : (M ^ d.toNat - m) + (M ^ d.toNat + m) = 2 * M ^ d.toNat := by omega
      rw [hadd]
      ring
    have htot_elec : (∑ i ∈ I, nelec i) + Rset.card = L' ^ d.toNat := by
      rw [hsum_nelec, hR_card]
      exact Nat.add_sub_of_le hILM
    have hdisj : (I : Set (Tiles d.toNat M L')).PairwiseDisjoint S :=
      fun i _ j _ hij => tiles_disjoint d.toNat h2 (Set.mem_univ i) (Set.mem_univ j) hij
    have hnelec_le : ∀ i ∈ I, nelec i ≤ 2 * (S i).card := by
      intro i _
      rw [tile_card h2 hbig i]
      dsimp only [nelec]
      split_ifs <;> omega
    have hr_le2 : Rset.card ≤ 2 * (Finset.univ \ I.biUnion S).card :=
      Nat.le_mul_of_pos_left _ two_pos
    have hpack := (pack_hub_with_rest (torusGraph d.toNat L') U S nelec I hdisj hnelec_le
      Finset.univ (fun _ _ => Finset.subset_univ _) hr_le2).2
    rw [partH_univ, htot_elec] at hpack
    have hph : eHub (torusGraph d.toNat M) U (M ^ d.toNat + m) =
        eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) := by
      have h1 := eHub_particle_hole (torusGraph d.toNat M) (torus_bipartite d.toNat M hm.2) U m
        (by rw [card_site]; exact hM)
      simpa [card_site] using h1
    have htile_ub : ∀ i ∈ I, partH (torusGraph d.toNat L') U (S i) (nelec i) ≤
        eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) + 2 * blockSurface d.toNat M := by
      intro i _
      rw [tile_partH h2 hbig i U (nelec i)]
      dsimp only [nelec]
      split_ifs with hi1
      · have hob := (abs_le.mp
          (abs_openCubeHub_sub_le d.toNat M U (n := M ^ d.toNat - m) (by omega))).2
        linarith
      · have hob := (abs_le.mp
          (abs_openCubeHub_sub_le d.toNat M U (n := M ^ d.toNat + m) (by omega))).2
        rw [hph] at hob
        linarith
    have hsum_ub : ∑ i ∈ I, partH (torusGraph d.toNat L') U (S i) (nelec i) ≤
        ((2 * bp : ℕ) : ℝ) *
          (eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) + 2 * blockSurface d.toNat M) := by
      refine (Finset.sum_le_sum htile_ub).trans ?_
      rw [Finset.sum_const, hI_card, nsmul_eq_mul]
    have hrest_ub : partH (torusGraph d.toNat L') U Rset Rset.card ≤ 0 :=
      partH_card_nonpos (torusGraph d.toNat L') U Rset
    have hL'_ub : eHub (torusGraph d.toNat L') U (L' ^ d.toNat) ≤
        ((2 * bp : ℕ) : ℝ) *
          (eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) + 2 * blockSurface d.toNat M) := by
      linarith
    have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat := pow_pos (Nat.cast_pos.mpr hMp) d.toNat
    have hL'pow : (0 : ℝ) < (L' : ℝ) ^ d.toNat :=
      pow_pos (Nat.cast_pos.mpr (NeZero.pos L')) d.toNat
    have hbox_ub : eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) + 2 * blockSurface d.toNat M ≤
        (M : ℝ) ^ d.toNat * (rawHub d U M m + 4 * (d.toNat : ℝ) / M) := by
      have hs := two_blockSurface_div_le d.toNat M
      rw [div_le_iff₀' hMpow] at hs
      have hr : eHub (torusGraph d.toNat M) U (M ^ d.toNat - m) =
          (M : ℝ) ^ d.toNat * rawHub d U M m := by
        rw [rawHub_eq]; unfold torusSites; push_cast; field_simp
      linarith
    have hmul_ub := hL'_ub.trans (mul_le_mul_of_nonneg_left hbox_ub (Nat.cast_nonneg _))
    have hdiv := div_le_div_of_nonneg_right hmul_ub hL'pow.le
    have hrawL' : rawHub d U L' 0 =
        eHub (torusGraph d.toNat L') U (L' ^ d.toNat) / (L' : ℝ) ^ d.toNat := by
      rw [rawHub_eq, Nat.sub_zero]; unfold torusSites; push_cast; rfl
    rw [← hrawL'] at hdiv
    refine hdiv.trans (le_of_eq ?_)
    ring
  have hlimL : Tendsto (fun n => rawHub d U (side n) 0) atTop (𝓝 (e0 d U)) :=
    tendsto_rawHub_zero_only d hU side side_size side_top
  have hpair_frac : Tendsto (fun K : ℕ =>
      ((2 * (boxCount d.toNat M K / 2) : ℕ) : ℝ) *
        (M : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat) atTop (𝓝 1) := by
    have hhi := tendsto_box_frac d hMp
    have hlo : Tendsto (fun K : ℕ =>
        (boxCount d.toNat M K : ℝ) * (M : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat -
          (M : ℝ) ^ d.toNat / (K : ℝ) ^ d.toNat)
        atTop (𝓝 1) := by
      simpa using hhi.sub (tendsto_inv_vol d ((M : ℝ) ^ d.toNat))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with K _
      have hKpow : (0 : ℝ) ≤ (K : ℝ) ^ d.toNat := by positivity
      have hMpow : (0 : ℝ) ≤ (M : ℝ) ^ d.toNat := by positivity
      have hnat : (boxCount d.toNat M K : ℝ) - 1 ≤
          ((2 * (boxCount d.toNat M K / 2) : ℕ) : ℝ) := by
        have h1 : boxCount d.toNat M K ≤ 2 * (boxCount d.toNat M K / 2) + 1 := by omega
        have hc : (boxCount d.toNat M K : ℝ) ≤
            ((2 * (boxCount d.toNat M K / 2) + 1 : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_add, Nat.cast_one] at hc
        linarith
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hKpow
      have hm1 := mul_le_mul_of_nonneg_right hnat hMpow
      linarith
    · refine Eventually.of_forall fun K => ?_
      have hnat : ((2 * (boxCount d.toNat M K / 2) : ℕ) : ℝ) ≤ (boxCount d.toNat M K : ℝ) := by
        exact_mod_cast (show 2 * (boxCount d.toNat M K / 2) ≤ boxCount d.toNat M K by omega)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnat (by positivity)) (by positivity)
  have hlimR : Tendsto (fun n =>
      (((2 * (boxCount d.toNat M (side n) / 2) : ℕ) : ℝ) *
          (M : ℝ) ^ d.toNat / (side n : ℝ) ^ d.toNat) *
        (rawHub d U M m + 4 * (d.toNat : ℝ) / M)) atTop
      (𝓝 (rawHub d U M m + 4 * (d.toNat : ℝ) / M)) := by
    have hc := (hpair_frac.comp side_top).mul_const (rawHub d U M m + 4 * (d.toNat : ℝ) / M)
    simpa only [Function.comp_apply, one_mul] using hc
  refine le_of_tendsto_of_tendsto hlimL hlimR ?_
  filter_upwards [side_top.eventually_ge_atTop (M + 2)] with n hn
  exact hfin (side n) (side_size n) hn

/-! ### Convergence in the three density regimes `δ = 0`, `δ = 1`, and `0 < δ < 1` -/

lemma tendsto_rawHub_at_zero (d : Dim) {U : ℝ} (hU : 0 ≤ U) (L h : ℕ → ℕ)
    (hle : ∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n))
    (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 0)) :
    Tendsto (fun n => rawHub d U (L n) (h n)) atTop (𝓝 (e0 d U)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hLr : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    have herr : Tendsto (fun n => 4 * (d.toNat : ℝ) / (L n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLr
    filter_upwards [herr.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
    have hlo := e0_le_rawHub d hU (hle n).1 (hle n).2
    linarith
  · intro b hb
    obtain ⟨w, ⟨M, hm, hw'⟩, hwb⟩ := exists_lt_of_csInf_lt (zeroTrials_nonempty d U) hb
    have hMp : 0 < M := by have := hm.1; omega
    have h1 : Tendsto (fun n =>
        1 - (boxCount d.toNat M (L n) : ℝ) * (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
        atTop (𝓝 0) := by
      have hs := ((tendsto_box_frac d hMp).comp hL).const_sub (1 : ℝ)
      rw [sub_self] at hs
      exact hs
    have h2 : Tendsto (fun n =>
        holeDensity d (L n) (h n) + (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
        atTop (𝓝 0) := by
      simpa only [Function.comp_apply, add_zero] using
        hd.add ((tendsto_inv_vol d ((M : ℝ) ^ d.toNat)).comp hL)
    have hrem : Tendsto (fun n =>
        (2 * (d.toNat : ℝ) + U / 2) *
          max (1 - (boxCount d.toNat M (L n) : ℝ) * (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
            (holeDensity d (L n) (h n) + (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat))
        atTop (𝓝 0) := by
      have hm1 := (h1.max h2).const_mul (2 * (d.toNat : ℝ) + U / 2)
      simpa only [Function.comp_apply, max_self, mul_zero] using hm1
    filter_upwards [hL.eventually_ge_atTop (M + 2),
      hrem.eventually (gt_mem_nhds (sub_pos.mpr hwb))] with n hbig hsmall
    have hup := rawHub_zero_template_upper d hU hm (hle n).1 hbig (hle n).2
    rw [hw'] at hsmall
    linarith

lemma tendsto_rawHub_at_one (d : Dim) {U : ℝ} (hU : 0 ≤ U) (L h : ℕ → ℕ)
    (hle : ∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n))
    (hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 1)) :
    Tendsto (fun n => rawHub d U (L n) (h n)) atTop (𝓝 (U / 2)) := by
  have hup : Tendsto (fun n => U / 2 * holeDensity d (L n) (h n)) atTop (𝓝 (U / 2)) := by
    simpa only [mul_one] using hd.const_mul (U / 2)
  have hlo : Tendsto (fun n =>
      U / 2 * holeDensity d (L n) (h n) -
        2 * (d.toNat : ℝ) * (1 - holeDensity d (L n) (h n))) atTop (𝓝 (U / 2)) := by
    have hsub : Tendsto (fun n => 2 * (d.toNat : ℝ) * (1 - holeDensity d (L n) (h n)))
        atTop (𝓝 0) := by
      have hs := (hd.const_sub (1 : ℝ)).const_mul (2 * (d.toNat : ℝ))
      rwa [sub_self, mul_zero] at hs
    simpa only [sub_zero] using hup.sub hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    exact rawHub_ge_endpoint d hU (hle n).2
  · let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    exact rawHub_le_endpoint d U (hle n).2

def midTrials (d : Dim) (U δ : ℝ) : Set ℝ :=
  {r | ∃ L k : ℕ, IsEvenTorusSize L ∧ 0 < k ∧ k < torusSites d L ∧
    r = rawHub d U L k + 4 * (d.toNat : ℝ) / L +
      (2 * (d.toNat : ℝ) + U / 2) * mismatch δ (holeDensity d L k)}

lemma midTrials_nonempty (d : Dim) (U δ : ℝ) : (midTrials d U δ).Nonempty := by
  refine ⟨_, side 0, 1, side_size 0, zero_lt_one, ?_, rfl⟩
  cases d <;> decide

lemma holeDensity_pos_lt_one (d : Dim) {L k : ℕ} [NeZero L]
    (hk0 : 0 < k) (hk1 : k < torusSites d L) :
    0 < holeDensity d L k ∧ holeDensity d L k < 1 := by
  have hN : (0 : ℝ) < (torusSites d L : ℝ) := torusSites_pos_real d
  unfold holeDensity
  refine ⟨div_pos (Nat.cast_pos.mpr hk0) hN, (div_lt_one hN).mpr (by exact_mod_cast hk1)⟩

lemma midTrials_bddBelow (d : Dim) {U : ℝ} (hU : 0 ≤ U) (δ : ℝ) :
    BddBelow (midTrials d U δ) := by
  refine ⟨-(2 * (d.toNat : ℝ)), ?_⟩
  rintro _ ⟨L, k, hl, hk0, hk1, rfl⟩
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  obtain ⟨hd0, hd1⟩ := holeDensity_pos_lt_one d hk0 hk1
  have h1 := rawHub_lower d hU (L := L) k
  have h2 : (0 : ℝ) ≤ 4 * (d.toNat : ℝ) / L := by positivity
  have h3 : 0 ≤ (2 * (d.toNat : ℝ) + U / 2) * mismatch δ (holeDensity d L k) :=
    mul_nonneg (by positivity) (mismatch_nonneg δ hd0 hd1)
  linarith

lemma tendsto_rawHub_at_mid (d : Dim) {U : ℝ} (hU : 0 ≤ U) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (L h : ℕ → ℕ)
    (hle : ∀ n, IsEvenTorusSize (L n) ∧ h n ≤ torusSites d (L n))
    (hL : Tendsto L atTop atTop)
    (hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 δ)) :
    Tendsto (fun n => rawHub d U (L n) (h n)) atTop (𝓝 (sInf (midTrials d U δ))) := by
  set E := sInf (midTrials d U δ)
  rw [tendsto_order]
  constructor
  · intro a ha
    have hLr : Tendsto (fun n => (L n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hL
    have hsurf : Tendsto (fun n => 4 * (d.toNat : ℝ) / (L n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hLr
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
        4 * (d.toNat : ℝ) / (L n : ℝ) +
          (2 * (d.toNat : ℝ) + U / 2) * mismatch δ (holeDensity d (L n) (h n)))
        atTop (𝓝 0) := by
      have hm := (hmis1.max hmis2).const_mul (2 * (d.toNat : ℝ) + U / 2)
      simpa only [mismatch, max_self, mul_zero, add_zero] using hsurf.add hm
    filter_upwards [hd.eventually (lt_mem_nhds hδ0), hd.eventually (gt_mem_nhds hδ1),
      herr.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hpos hlt1 hsmall
    let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
    have hN : (0 : ℝ) < (torusSites d (L n) : ℝ) := torusSites_pos_real d
    have hh0 : 0 < h n := by
      by_contra h0
      have hz : h n = 0 := by omega
      have : ¬(0 < holeDensity d (L n) (h n)) := by simp [holeDensity, hz]
      exact this hpos
    have hh1 : h n < torusSites d (L n) := by
      change (h n : ℝ) / (torusSites d (L n) : ℝ) < 1 at hlt1
      rw [div_lt_one hN] at hlt1
      exact_mod_cast hlt1
    have hlo : E ≤ rawHub d U (L n) (h n) + 4 * (d.toNat : ℝ) / (L n : ℝ) +
        (2 * (d.toNat : ℝ) + U / 2) * mismatch δ (holeDensity d (L n) (h n)) :=
      csInf_le (midTrials_bddBelow d hU δ) ⟨L n, h n, (hle n).1, hh0, hh1, rfl⟩
    linarith
  · intro b hb
    obtain ⟨w, ⟨M, k, hm, hk0, hk1, hw'⟩, hwb⟩ :=
      exists_lt_of_csInf_lt (midTrials_nonempty d U δ) hb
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
        rawHub d U M k + 4 * (d.toNat : ℝ) / M +
          (2 * (d.toNat : ℝ) + U / 2) *
            max (1 - (boxCount d.toNat M (L n) : ℝ) * (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat)
              (mismatch (holeDensity d (L n) (h n)) y +
                (M : ℝ) ^ d.toNat / (L n : ℝ) ^ d.toNat))
        atTop (𝓝 w) := by
      have hmax : max (0 : ℝ) (mismatch δ y) = mismatch δ y :=
        max_eq_right (mismatch_nonneg δ hy0 hy1)
      have hm1 := ((h1.max h2).const_mul (2 * (d.toNat : ℝ) + U / 2)).const_add
        (rawHub d U M k + 4 * (d.toNat : ℝ) / M)
      rw [hmax, ← hw'] at hm1
      exact hm1
    filter_upwards [hL.eventually_ge_atTop (M + 2),
      hrhs.eventually (gt_mem_nhds hwb)] with n hbig hlt
    have hup := rawHub_mid_template_upper d hU hm (hle n).1 hbig hk0 hk1 (hle n).2
    exact hup.trans_lt hlt

/-- Limiting centered Hubbard ground energy per site on `δ ∈ [0, 1]`. -/
def rawE (d : Dim) (U δ : ℝ) : ℝ :=
  if δ ≤ 0 then e0 d U
  else if 1 ≤ δ then U / 2
  else sInf (midTrials d U δ)

/-- The raw centered Hubbard energy per site converges along every sequence of even tori
for all `0 ≤ U` and all hole densities `δ ∈ [0, 1]`. -/
theorem hasLimit_rawHub (d : Dim) {U : ℝ} (hU : 0 ≤ U) :
    HasLimit d (rawHub d U) (rawE d U) := by
  intro δ hδ L h hle hL hd
  unfold rawE
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp only [le_refl, ite_true]
    exact tendsto_rawHub_at_zero d hU L h hle hL hd
  · rw [ite_eq_right (not_le.mpr hδ0)]
    rcases eq_or_lt_of_le hδ.2 with hδ1 | hδ1
    · subst hδ1
      simp only [le_refl, ite_true]
      exact tendsto_rawHub_at_one d hU L h hle hd
    · rw [ite_eq_right (not_le.mpr hδ1)]
      exact tendsto_rawHub_at_mid d hU hδ0 hδ1 L h hle hL hd

end FixedU
