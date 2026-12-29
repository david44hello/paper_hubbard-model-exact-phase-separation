-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HPacking
public import WeakExchange.Bulk
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys WeakExchange
open scoped BigOperators

/-- Limiting excess energy derived from the raw centered Hubbard thermodynamic limit. -/
def hubLimitAux (d : Dim) (U δ : ℝ) : ℝ :=
  rawE d U δ - rawE d U 0 - (U / 2 - 2 * d.toReal) * δ

lemma hasLimit_hubLimitAux (d : Dim) {U : ℝ} (hU : 0 ≤ U) :
    HasLimit d (hubExcess d U) (hubLimitAux d U) := by
  have hraw := hasLimit_rawHub d hU
  intro δ hδ L h hle hL hd
  have h1 := hraw δ hδ L h hle hL hd
  have h0 := hraw 0 ⟨le_rfl, zero_le_one⟩ L (fun _ => 0)
    (fun n => ⟨(hle n).1, Nat.zero_le _⟩) hL
    (by simp only [holeDensity, Nat.cast_zero, zero_div]; exact tendsto_const_nhds)
  have hlin := hd.const_mul (U / 2 - 2 * d.toReal)
  have hcomb := (h1.sub h0).sub hlin
  refine hcomb.congr' (Eventually.of_forall fun n => ?_)
  let _ : NeZero (L n) := ⟨even_size_ne_zero (hle n).1⟩
  dsimp only
  exact (hubExcess_eq_rawHub d U (L n) (h n)).symm

lemma hubEnergy_eq_aux (d : Dim) {U : ℝ} (hU : 0 ≤ U) {δ : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    hubEnergy d U δ = hubLimitAux d U δ := by
  have ht := hasLimit_hubLimitAux d hU δ hδ side (rounded d δ)
    (fun n => ⟨side_size n, rounded_le d hδ n⟩) side_top (density_rounded d hδ.1)
  exact ht.limsup_eq

@[simp] lemma hubExcess_zero (d : Dim) (U : ℝ) (L : ℕ) :
    hubExcess d U L 0 = 0 := by
  by_cases h : L = 0
  · simp [hubExcess, h]
  · let _ : NeZero L := ⟨h⟩
    simp [hubExcess, dite_eq_right h, torusX, excessX]

@[simp] lemma hubEnergy_zero (d : Dim) (U : ℝ) :
    hubEnergy d U 0 = 0 := by
  have h0 : (fun n => hubExcess d U (side n) (rounded d 0 n)) = fun _ => 0 := by
    funext n
    have hr : rounded d 0 n = 0 := by simp [rounded]
    rw [hr, hubExcess_zero]
  unfold hubEnergy
  rw [h0]
  exact (tendsto_const_nhds (x := (0 : ℝ))).limsup_eq

lemma limit_rounded_hub {d : Dim} {U δ : ℝ}
    (ht : HasLimit d (hubExcess d U) (hubEnergy d U))
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => hubExcess d U (side n) (rounded d δ n))
      atTop (𝓝 (hubEnergy d U δ)) :=
  ht δ hδ side (rounded d δ) (fun n => ⟨side_size n, rounded_le d hδ n⟩)
    side_top (density_rounded d hδ.1)

/-- Uniform convergence near one limiting density along sufficiently large even tori. -/
theorem local_uniform_hub {d : Dim} {U x ε : ℝ}
    (ht : HasLimit d (hubExcess d U) (hubEnergy d U))
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (he : 0 < ε) :
    ∃ n : ℕ, ∀ L h : ℕ, IsEvenTorusSize L → h ≤ torusSites d L → n ≤ L →
      dist (holeDensity d L h) x < 1 / ((n : ℝ) + 1) →
      dist (hubExcess d U L h) (hubEnergy d U x) < ε := by
  by_contra! bad
  choose L h hsz hh hbig hdist hbad using bad
  have hl : Tendsto L atTop atTop := tendsto_atTop_mono hbig tendsto_id
  have hd : Tendsto (fun n => holeDensity d (L n) (h n)) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hn := ht x hx L h (fun n => ⟨hsz n, hh n⟩) hl hd
  obtain ⟨n, hn'⟩ := (Metric.tendsto_nhds.mp hn ε he).exists
  exact (hbad n).not_gt hn'

theorem continuousOn_hubEnergy {d : Dim} {U : ℝ}
    (ht : HasLimit d (hubExcess d U) (hubEnergy d U)) :
    ContinuousOn (hubEnergy d U) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε he
  obtain ⟨n, hn⟩ := local_uniform_hub ht hx (half_pos he)
  let r := 1 / ((n : ℝ) + 1)
  refine ⟨r, by unfold r; positivity, ?_⟩
  intro y hy hyx
  have hlim := (limit_rounded_hub ht hy).dist (tendsto_const_nhds (x := hubEnergy d U x))
  have near := (density_rounded d hy.1).dist (tendsto_const_nhds (x := x))
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto hlim
  filter_upwards [side_top.eventually_ge_atTop n, near.eventually (gt_mem_nhds hyx)]
    with k hk hnear
  exact (hn _ _ (side_size k) (rounded_le d hy k) hk hnear).le

lemma holeDensity_mem_Icc (d : Dim) {L h : ℕ} [NeZero L] (hh : h ≤ torusSites d L) :
    holeDensity d L h ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (torusSites d L : ℝ) := torusSites_pos_real d
  unfold holeDensity
  exact ⟨by positivity, (div_le_one hN).mpr (by exact_mod_cast hh)⟩

/-- Mixing two populations of `L`-blocks inside an `M`-torus with vacuum on the
negligible boundary leftover yields convexity of `rawE d U`. -/
lemma rawE_mix_le (d : Dim) {U : ℝ} (hU : 0 ≤ U) {L h k : ℕ}
    (hl : IsEvenTorusSize L) (hh : h ≤ torusSites d L) (hk : k ≤ torusSites d L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    rawE d U (mixDensity d L h k t) ≤
      t * rawHub d U L h + (1 - t) * rawHub d U L k + 4 * (d.toNat : ℝ) / L := by
  let _ : NeZero L := ⟨even_size_ne_zero hl⟩
  have hLp : 0 < L := by have := hl.1; omega
  have h2 : 2 ≤ L := by have := hl.1; omega
  have hmix_mem : mixDensity d L h k t ∈ Set.Icc (0 : ℝ) 1 := by
    unfold mixDensity
    exact (convex_Icc (0 : ℝ) 1) (holeDensity_mem_Icc d hh) (holeDensity_mem_Icc d hk)
      ht.1 (sub_nonneg.mpr ht.2) (by ring)
  let mSeq : ℕ → ℕ := fun l =>
    let M := side l
    M ^ d.toNat - (firstCount d.toNat L t M * (L ^ d.toNat - h) +
      (boxCount d.toNat L M - firstCount d.toNat L t M) * (L ^ d.toNat - k))
  have hetot_le : ∀ M : ℕ,
      firstCount d.toNat L t M * (L ^ d.toNat - h) +
        (boxCount d.toNat L M - firstCount d.toNat L t M) * (L ^ d.toNat - k) ≤
        boxCount d.toNat L M * L ^ d.toNat := by
    intro M
    have hf := firstCount_le d.toNat L M ht
    have h1 : firstCount d.toNat L t M * (L ^ d.toNat - h) ≤
        firstCount d.toNat L t M * L ^ d.toNat :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h2' : (boxCount d.toNat L M - firstCount d.toNat L t M) * (L ^ d.toNat - k) ≤
        (boxCount d.toNat L M - firstCount d.toNat L t M) * L ^ d.toNat :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc firstCount d.toNat L t M * (L ^ d.toNat - h) +
          (boxCount d.toNat L M - firstCount d.toNat L t M) * (L ^ d.toNat - k)
        ≤ firstCount d.toNat L t M * L ^ d.toNat +
            (boxCount d.toNat L M - firstCount d.toNat L t M) * L ^ d.toNat :=
          Nat.add_le_add h1 h2'
      _ = boxCount d.toNat L M * L ^ d.toNat := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hf]
  have hbox_le_vol : ∀ M : ℕ, boxCount d.toNat L M * L ^ d.toNat ≤ M ^ d.toNat := by
    intro M
    unfold boxCount
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self M L) d.toNat
  have hmSeq_le : ∀ l : ℕ, mSeq l ≤ torusSites d (side l) := fun _ => Nat.sub_le _ _
  have hdens : Tendsto (fun l => holeDensity d (side l) (mSeq l))
      atTop (𝓝 (mixDensity d L h k t)) := by
    have hme := (mix_electrons d hLp hh hk ht).comp side_top
    have hs := hme.const_sub (1 : ℝ)
    rw [show (1 : ℝ) - (1 - mixDensity d L h k t) = mixDensity d L h k t by ring] at hs
    refine hs.congr fun l => ?_
    let M := side l
    have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat :=
      pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) d.toNat
    have he_le : firstCount d.toNat L t M * (L ^ d.toNat - h) +
        (boxCount d.toNat L M - firstCount d.toNat L t M) * (L ^ d.toNat - k) ≤ M ^ d.toNat :=
      (hetot_le M).trans (hbox_le_vol M)
    dsimp only [Function.comp_apply, mSeq]
    unfold holeDensity torusSites mixBoxes ecount
    rw [Nat.cast_sub he_le]
    push_cast
    rw [sub_div, div_self hMpow.ne']
    ring
  have hlimL : Tendsto (fun l => rawHub d U (side l) (mSeq l))
      atTop (𝓝 (rawE d U (mixDensity d L h k t))) :=
    hasLimit_rawHub d hU (mixDensity d L h k t) hmix_mem side mSeq
      (fun l => ⟨side_size l, hmSeq_le l⟩) side_top hdens
  let val : ℕ → ℝ := fun a => eHub (torusGraph d.toNat L) U (L ^ d.toNat - a) +
    2 * blockSurface d.toNat L
  have hfin : ∀ l : ℕ, L + 2 ≤ side l →
      rawHub d U (side l) (mSeq l) ≤
        mixBoxes d L (side l) t (val h) (val k) +
          U / 2 * (1 - (boxCount d.toNat L (side l) : ℝ) *
            (L : ℝ) ^ d.toNat / (side l : ℝ) ^ d.toNat) := by
    intro l hbig
    let M := side l
    have hcardT : Fintype.card (Tiles d.toNat L M) = boxCount d.toNat L M := by
      simp [Tiles, boxCount]
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Tiles d.toNat L M))) (n := firstCount d.toNat L t M)
      (by rw [Finset.card_univ, hcardT]; exact firstCount_le d.toNat L M ht)
    let S := tile (d := d.toNat) (L := L) (M := M)
    let count : Tiles d.toNat L M → ℕ := fun i => if i ∈ A then h else k
    let nelec : Tiles d.toNat L M → ℕ := fun i => L ^ d.toNat - count i
    have hsum_nelec : ∑ i : Tiles d.toNat L M, nelec i =
        firstCount d.toNat L t M * (L ^ d.toNat - h) +
          (boxCount d.toNat L M - firstCount d.toNat L t M) * (L ^ d.toNat - k) := by
      rw [← Finset.sum_add_sum_compl A]
      congr 1
      · calc ∑ i ∈ A, nelec i
            = ∑ _i ∈ A, (L ^ d.toNat - h) :=
              Finset.sum_congr rfl fun i hi => by dsimp only [nelec, count]; rw [ite_eq_left hi]
          _ = firstCount d.toNat L t M * (L ^ d.toNat - h) := by
              rw [Finset.sum_const, hA, smul_eq_mul]
      · calc ∑ i ∈ Aᶜ, nelec i
            = ∑ _i ∈ Aᶜ, (L ^ d.toNat - k) :=
              Finset.sum_congr rfl fun i hi => by
                dsimp only [nelec, count]; rw [ite_eq_right (Finset.mem_compl.mp hi)]
          _ = (boxCount d.toNat L M - firstCount d.toNat L t M) * (L ^ d.toNat - k) := by
              rw [Finset.sum_const, Finset.card_compl, hcardT, hA, smul_eq_mul]
    have hdisj : ((Finset.univ : Finset (Tiles d.toNat L M)) : Set (Tiles d.toNat L M)).PairwiseDisjoint S :=
      fun i _ j _ hij => tiles_disjoint d.toNat h2 (Set.mem_univ i) (Set.mem_univ j) hij
    have hnelec_le : ∀ i ∈ (Finset.univ : Finset (Tiles d.toNat L M)), nelec i ≤ 2 * (S i).card := by
      intro i _
      rw [tile_card h2 hbig i]
      dsimp only [nelec]
      omega
    have hpack := (pack_hub_with_rest (torusGraph d.toNat M) U S nelec Finset.univ hdisj
      hnelec_le Finset.univ (fun _ _ => Finset.subset_univ _) (r := 0) (Nat.zero_le _)).2
    have he_le : (∑ i : Tiles d.toNat L M, nelec i) ≤ M ^ d.toNat := by
      rw [hsum_nelec]
      exact (hetot_le M).trans (hbox_le_vol M)
    have hsub_sub : M ^ d.toNat - mSeq l = (∑ i : Tiles d.toNat L M, nelec i) + 0 := by
      dsimp only [mSeq, M]
      rw [← hsum_nelec, Nat.add_zero, Nat.sub_sub_self he_le]
    rw [partH_univ, ← hsub_sub] at hpack
    have htiles_le : ∑ i : Tiles d.toNat L M, partH (torusGraph d.toNat M) U (S i) (nelec i) ≤
        ∑ i : Tiles d.toNat L M, val (count i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [tile_partH h2 hbig i U (nelec i)]
      have hob := (abs_le.mp (abs_openCubeHub_sub_le d.toNat L U (n := nelec i)
        (by dsimp only [nelec]; omega))).2
      dsimp only [val, nelec]
      linarith
    obtain ⟨hbi_card, hQLM⟩ := card_biUnion_tiles h2 hbig (Finset.univ : Finset (Tiles d.toNat L M))
    rw [Finset.card_univ, hcardT] at hbi_card hQLM
    let Rset : Finset (Site d.toNat M) := Finset.univ \ Finset.univ.biUnion S
    have hR_card : Rset.card = M ^ d.toNat - boxCount d.toNat L M * L ^ d.toNat := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_site, hbi_card]
    have hrest_le : partH (torusGraph d.toNat M) U Rset 0 ≤
        U / 2 * ((M : ℝ) ^ d.toNat - (boxCount d.toNat L M : ℝ) * (L : ℝ) ^ d.toNat) := by
      have h1 := partH_le_half_U_sub (torusGraph d.toNat M) U Rset (Nat.zero_le _)
      rw [Nat.sub_zero, hR_card, Nat.cast_sub hQLM] at h1
      push_cast at h1
      exact h1
    have htot := hpack.trans (add_le_add htiles_le hrest_le)
    have hMpow : (0 : ℝ) < (M : ℝ) ^ d.toNat :=
      pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) d.toNat
    have hdiv := div_le_div_of_nonneg_right htot hMpow.le
    have hrawM : rawHub d U M (mSeq l) =
        eHub (torusGraph d.toNat M) U (M ^ d.toNat - mSeq l) / (M : ℝ) ^ d.toNat := by
      rw [rawHub_eq]; unfold torusSites; push_cast; rfl
    have hmix_sum : (∑ i : Tiles d.toNat L M, val (count i)) / (M : ℝ) ^ d.toNat =
        mixBoxes d L M t (val h) (val k) := by
      dsimp only [count]
      rw [two_populations A h k val, hA, hcardT]
      unfold mixBoxes
      ring
    rw [← hrawM, add_div, hmix_sum] at hdiv
    refine hdiv.trans (le_of_eq ?_)
    have hSpow : ((side l : ℝ) ^ d.toNat) ≠ 0 := by dsimp only [M] at hMpow; exact hMpow.ne'
    dsimp only [M]
    field_simp
  have hlimR1 : Tendsto (fun l => mixBoxes d L (side l) t (val h) (val k))
      atTop (𝓝 ((t * val h + (1 - t) * val k) / (L : ℝ) ^ d.toNat)) :=
    (mixed_limit d hLp ht (val h) (val k)).comp side_top
  have hlimR2 : Tendsto (fun l =>
      U / 2 * (1 - (boxCount d.toNat L (side l) : ℝ) *
        (L : ℝ) ^ d.toNat / (side l : ℝ) ^ d.toNat)) atTop (𝓝 0) := by
    have hs := ((tendsto_box_frac d hLp).comp side_top).const_sub (1 : ℝ)
    rw [sub_self] at hs
    have hm1 := hs.const_mul (U / 2)
    simpa only [Function.comp_apply, mul_zero] using hm1
  have hlimR := hlimR1.add hlimR2
  rw [add_zero] at hlimR
  have hle_lim : rawE d U (mixDensity d L h k t) ≤
      (t * val h + (1 - t) * val k) / (L : ℝ) ^ d.toNat := by
    refine le_of_tendsto_of_tendsto hlimL hlimR ?_
    filter_upwards [side_top.eventually_ge_atTop (L + 2)] with l hl_big
    exact hfin l hl_big
  refine hle_lim.trans ?_
  have hsurf := two_blockSurface_div_le d.toNat L
  have hraw_h : eHub (torusGraph d.toNat L) U (L ^ d.toNat - h) / (L : ℝ) ^ d.toNat =
      rawHub d U L h := by
    rw [rawHub_eq]; unfold torusSites; push_cast; rfl
  have hraw_k : eHub (torusGraph d.toNat L) U (L ^ d.toNat - k) / (L : ℝ) ^ d.toNat =
      rawHub d U L k := by
    rw [rawHub_eq]; unfold torusSites; push_cast; rfl
  have hsplit : (t * val h + (1 - t) * val k) / (L : ℝ) ^ d.toNat =
      t * rawHub d U L h + (1 - t) * rawHub d U L k +
        2 * blockSurface d.toNat L / (L : ℝ) ^ d.toNat := by
    dsimp only [val]
    rw [← hraw_h, ← hraw_k]
    ring
  rw [hsplit]
  linarith

/-- Convexity of `hubEnergy d U` on `[0, 1]` for every `0 < U`. -/
theorem convexOn_hubEnergy (d : Dim) {U : ℝ} (hU : 0 < U)
    (ht : HasLimit d (hubExcess d U) (hubEnergy d U)) :
    ConvexOn ℝ (Set.Icc 0 1) (hubEnergy d U) := by
  have hcont := continuousOn_hubEnergy ht
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul]
  let z := u * x + v * y
  have hz : z ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy hu hv huv
  have hv_eq : 1 - u = v := by linarith
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu, by linarith⟩
  let zSeq : ℕ → ℝ := fun n =>
    mixDensity d (side n) (rounded d x n) (rounded d y n) u
  have hzSeq_mem : ∀ n, zSeq n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    unfold zSeq mixDensity
    exact (convex_Icc 0 1)
      (holeDensity_mem_Icc d (rounded_le d hx n))
      (holeDensity_mem_Icc d (rounded_le d hy n))
      hu (by linarith) (by ring)
  have hzSeq_lim : Tendsto zSeq atTop (𝓝 z) := by
    have h1 := (density_rounded d hx.1).const_mul u
    have h2 := (density_rounded d hy.1).const_mul (1 - u)
    have h3 := h1.add h2
    have hzeq : u * x + (1 - u) * y = z := by unfold z; rw [hv_eq]
    rw [hzeq] at h3
    exact h3
  have hLHS : Tendsto (fun n => hubEnergy d U (zSeq n)) atTop (𝓝 (hubEnergy d U z)) := by
    have hnhds : Tendsto zSeq atTop (𝓝[Set.Icc (0 : ℝ) 1] z) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzSeq_lim, Eventually.of_forall hzSeq_mem⟩
    exact (hcont z hz).tendsto.comp hnhds
  have hraw0 : Tendsto (fun n => rawHub d U (side n) 0 - rawE d U 0) atTop (𝓝 0) := by
    have h0 := hasLimit_rawHub d hU.le 0 ⟨le_rfl, zero_le_one⟩ side (fun _ => 0)
      (fun n => ⟨side_size n, Nat.zero_le _⟩) side_top
      (by simp only [holeDensity, Nat.cast_zero, zero_div]; exact tendsto_const_nhds)
    have hs := h0.sub_const (rawE d U 0)
    rwa [sub_self] at hs
  have hsurf0 : Tendsto (fun n => 4 * (d.toNat : ℝ) / (side n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp side_top)
  have hRHS : Tendsto (fun n =>
      u * hubExcess d U (side n) (rounded d x n) +
        v * hubExcess d U (side n) (rounded d y n) +
        (rawHub d U (side n) 0 - rawE d U 0) +
        4 * (d.toNat : ℝ) / (side n : ℝ))
      atTop (𝓝 (u * hubEnergy d U x + v * hubEnergy d U y)) := by
    have hxE := (limit_rounded_hub ht hx).const_mul u
    have hyE := (limit_rounded_hub ht hy).const_mul v
    simpa only [add_zero] using ((hxE.add hyE).add hraw0).add hsurf0
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n => ?_)
  have hmix := rawE_mix_le d hU.le (side_size n) (rounded_le d hx n) (rounded_le d hy n) hu_mem
  have heqZ := hubEnergy_eq_aux d hU.le (hzSeq_mem n)
  have hexX := hubExcess_eq_rawHub d U (side n) (rounded d x n)
  have hexY := hubExcess_eq_rawHub d U (side n) (rounded d y n)
  dsimp only [zSeq] at heqZ ⊢
  rw [heqZ, hubLimitAux, hexX, hexY, ← hv_eq]
  unfold mixDensity at hmix ⊢
  linarith

end FixedU
