-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from WeakExchange.OutsideCells, using the uncompressed kernel throughout.
module

public import WeakExchange.CellMask
public import WeakExchange.AbsorbGain
public import WeakExchange.OutsideCells
import all WeakExchange.OutsideCells
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange.Outside
open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder

variable {d : Dim} {L q : ℕ} [NeZero L]

set_option maxHeartbeats 2400000 in
/-- Classification before compression uses the original trace. Thus the
empty volume is controlled by raw bad cells with no loss of trace. -/
theorem raw_empty_le (D : Grid d L q) (hqL : q ≤ L)
    {b R w η : ℝ} (hb : 0 ≤ b) (hR : 0 < R)
    (hw : 1 ≤ w) (hη : 0 ≤ η)
    (K : Cells d L R w) (hkq : 4 * K.k ≤ 3 * q)
    {z : Sites d L} (hz : z ∈ corners d L q)
    (p : Pair d L) (Ω : Region d L)
    (hfull : ∀ a ∈ enlargedCorners d L q 1 z, 1-b ≤ Absorb.cubeOcc p D R a) :
    let s₁ := (q : ℝ) / R
    K.rawEmptyVolume η p Ω (enlarged d L q z) ≤
      ((2 : ℝ) ^ d.toNat * 3 ^ d.toNat * b +
        ((2 : ℝ) ^ d.toNat / rhoStarConst d) * (40 / w) ^ d.toNat * η) * s₁ ^ d.toNat +
      ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
        (∑ a ∈ enlargedCorners d L q 1 z, K.rawBadCharge η p Ω (enlarged d L q a)) := by
  intro s₁
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hρ_pos := Sec1.rhoStarConst_pos d
  have hs₁_pos : 0 < s₁ := div_pos (Nat.cast_pos.mpr D.positive) hR
  let N₁ := enlargedCorners d L q 1 z
  let Y₁ := enlarged d L q z
  let Y₂ := enlargedRegion d L q 2 z
  let W_z : Sites d L → ℝ := fun x => ∑ a ∈ N₁, D.χ a x ^ 2
  have hW_nn : ∀ x, 0 ≤ W_z x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hW_le1 : ∀ x, W_z x ≤ 1 := fun x => by
    calc
      W_z x ≤ ∑ a ∈ corners d L q, D.χ a x ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ = 1 := D.partition x
  have hW_on_Y₁ : ∀ x ∈ Y₁, 1 / (2 : ℝ) ^ d.toNat ≤ W_z x := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
    have haN : a ∈ N₁ := by simpa [N₁, enlargedCorners] using ha
    exact (D.onCube a (Finset.mem_filter.mp ha).1 x hxa).trans
      (Finset.single_le_sum (f := fun a' => D.χ a' x ^ 2) (fun _ _ => sq_nonneg _) haN)
  have hbox_supp : ∀ c ∈ K.origins, (∃ x ∈ K.box c, W_z x ≠ 0) →
      ∃ a ∈ N₁, c ∈ K.inside (enlarged d L q a) := by
    intro c hc ⟨x, hxc, hWx⟩
    have hex_a : ∃ a ∈ N₁, D.χ a x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hWx (Finset.sum_eq_zero fun a ha => by simp [hall a ha])
    obtain ⟨a, haN, hχa⟩ := hex_a
    exact ⟨a, haN, Finset.mem_filter.mpr ⟨hc,
      box_subset_enlarged_of_chi_ne_zero D hqL K hkq (Finset.mem_filter.mp haN).1 hxc hχa⟩⟩
  have hins_sub_Y₂ : ∀ a ∈ N₁, K.inside (enlarged d L q a) ⊆ K.inside Y₂ := by
    intro a haN c hc
    obtain ⟨hc_o, hc_sub⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hc_o, hc_sub.trans fun x hx => ?_⟩
    rcases Finset.mem_biUnion.mp hx with ⟨a', ha', hxa'⟩
    obtain ⟨ha'_c, ha'_d⟩ := Finset.mem_filter.mp ha'
    have hd_z : torusMaxDist a' z ≤ 2 * q := by
      have ht := torusMaxDist_triangle a' a z
      have haz := (Finset.mem_filter.mp haN).2
      omega
    exact Finset.mem_biUnion.mpr ⟨a', Finset.mem_filter.mpr ⟨ha'_c, hd_z⟩, hxa'⟩
  have hins_Y₁_sub_Y₂ : K.inside Y₁ ⊆ K.inside Y₂ := by
    have hzN : z ∈ N₁ := Finset.mem_filter.mpr ⟨hz, by simp [torusMaxDist]⟩
    exact hins_sub_Y₂ z hzN
  let ρ : Sites d L → ℝ := fun x => ∑ i : Fin 2, (p.Γ (x, i) (x, i)).re
  let ρ₀ : ℝ := rhoStarConst d / R ^ d.toNat
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x =>
    Finset.sum_nonneg fun i _ => (Complex.nonneg_iff.mp (p.positive.diag_nonneg (i := (x, i)))).1
  have hraw_le : ∑ x : Sites d L, W_z x * (ρ₀ - ρ x) ≤
      3 ^ d.toNat * b * rhoStarConst d * s₁ ^ d.toNat := by
    have hexp_a : ∑ x : Sites d L, W_z x * (ρ₀ - ρ x) =
        ∑ a ∈ N₁, ((∑ x : Sites d L, D.χ a x ^ 2) * ρ₀ -
          ∑ x : Sites d L, D.χ a x ^ 2 * ρ x) := by
      dsimp only [W_z]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hexp_a]
    have hper_a : ∀ a ∈ N₁,
        (∑ x : Sites d L, D.χ a x ^ 2) * ρ₀ - ∑ x : Sites d L, D.χ a x ^ 2 * ρ x ≤
          b * (rhoStarConst d * s₁ ^ d.toNat) := by
      intro a haN
      have ha_c := (Finset.mem_filter.mp haN).1
      have hmass : (∑ x : Sites d L, D.χ a x ^ 2) * ρ₀ = rhoStarConst d * s₁ ^ d.toNat := by
        rw [D.mass a ha_c]
        dsimp only [ρ₀, s₁]
        rw [div_pow]
        field_simp [hR.ne']
      have hfit := (le_div_iff₀ (mul_pos hρ_pos (pow_pos hs₁_pos d.toNat))).mp (hfull a haN)
      change (1-b) * (rhoStarConst d * s₁ ^ d.toNat) ≤ ∑ x, D.χ a x ^ 2 * ρ x at hfit
      rw [hmass]
      linarith only [hfit]
    have hsum_N₁ := Finset.sum_le_sum hper_a
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_N₁
    have hN₁_card : (N₁.card : ℝ) ≤ 3 ^ d.toNat := by
      exact_mod_cast enlargedCorners_card_le D.positive D.divides 1 hz
    have hmul_N₁ := mul_le_mul_of_nonneg_right hN₁_card
      (show 0 ≤ b * (rhoStarConst d * s₁ ^ d.toNat) by positivity)
    linarith
  -- Lower bound on `∑ x, W_z x * (ρ₀ - ρ x)` by partitioning into `c ∈ K.origins`
  let U_ins : Finset (Sites d L) := N₁.biUnion fun a => K.inside (enlarged d L q a)
  have hU_sub_Y₂ : U_ins ⊆ K.inside Y₂ := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨a, haN, hca⟩
    exact hins_sub_Y₂ a haN hca
  have hY₁_sub_U : K.inside Y₁ ⊆ U_ins := by
    intro c hc
    have hzN : z ∈ N₁ := Finset.mem_filter.mpr ⟨hz, by simp [torusMaxDist]⟩
    exact Finset.mem_biUnion.mpr ⟨z, hzN, hc⟩
  have hpart_U : ∑ x : Sites d L, W_z x * (ρ₀ - ρ x) =
      ∑ c ∈ U_ins, ∑ x ∈ K.box c, W_z x * (ρ₀ - ρ x) := by
    rw [cells_origins_partition K]
    symm
    refine Finset.sum_subset (fun c hc => ?_) (fun c hc hcU => ?_)
    · rcases Finset.mem_biUnion.mp hc with ⟨a, _, hca⟩
      exact (Finset.mem_filter.mp hca).1
    · refine Finset.sum_eq_zero fun x hxc => ?_
      have hW0 : W_z x = 0 := by
        by_contra hne
        obtain ⟨a, haN, hca⟩ := hbox_supp c hc ⟨x, hxc, hne⟩
        exact hcU (Finset.mem_biUnion.mpr ⟨a, haN, hca⟩)
      simp [hW0]
  open Classical in
  have hper_cell : ∀ c ∈ U_ins,
      (if c ∈ K.inside Y₁ ∧ p.emptyAt Ω R η (K.large c) then
        (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) else 0) -
      η -
      (if p.badAt Ω R η (K.large c) then 1 + p.localTrace (K.large c) else 0) ≤
      ∑ x ∈ K.box c, W_z x * (ρ₀ - ρ x) := by
    intro c hcU
    have hbox_large : K.box c ⊆ K.large c := cells_box_subset_large hw0 hR K c
    by_cases hfull_c : p.fullAt Ω R η (K.large c)
    · have hnot_bad : ¬p.badAt Ω R η (K.large c) := fun hb_c => hb_c.1 hfull_c

      by_cases hemp_c : p.emptyAt Ω R η (K.large c)
      · simp only [hnot_bad, ↓reduceIte, sub_zero]
        have hρ_box : ∑ x ∈ K.box c, W_z x * ρ x ≤ η := by
          calc
            ∑ x ∈ K.box c, W_z x * ρ x ≤ ∑ x ∈ K.box c, ρ x :=
              Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hρ_nn x) (hW_le1 x)
            _ ≤ p.localTrace (K.large c) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbox_large fun x _ _ => hρ_nn x
            _ ≤ η := hemp_c.2
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        by_cases hc1 : c ∈ K.inside Y₁
        · simp only [hc1, hemp_c, and_self, ↓reduceIte]
          have hlo1 : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) ≤
              ∑ x ∈ K.box c, W_z x * ρ₀ := by
            calc
              (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c)
                = ∑ _x ∈ K.box c, (1 / (2 : ℝ) ^ d.toNat) * ρ₀ := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    dsimp only [ρ₀, vol]; ring
              _ ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
                  Finset.sum_le_sum fun x hx =>
                    mul_le_mul_of_nonneg_right (hW_on_Y₁ x ((Finset.mem_filter.mp hc1).2 hx))
                      hρ₀_pos.le
          linarith
        · simp only [hc1, false_and, ↓reduceIte]
          have hlo0 : 0 ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hW_nn x) hρ₀_pos.le
          linarith
      · simp only [hemp_c, and_false, ↓reduceIte, hnot_bad, sub_zero, zero_sub]
        obtain ⟨_, χ, hχ_unit, _, htn⟩ := hfull_c
        let M : Kernel d L := Pair.block (d := d) (K.large c) (p.Γ - Pair.ballKernel d L R χ)
        let w_orb : Orb d L → ℝ := fun α => if α.1 ∈ K.box c then -W_z α.1 else 0
        have hw_abs : ∀ α : Orb d L, |w_orb α| ≤ 1 := fun α => by
          dsimp only [w_orb]
          split_ifs
          · rw [abs_neg, abs_of_nonneg (hW_nn α.1)]; exact hW_le1 α.1
          · simp
        have hdiag_eq : ∑ x ∈ K.box c, W_z x * (ρ₀ - ρ x) =
            ∑ α : Orb d L, w_orb α * (M α α).re := by
          rw [Fintype.sum_prod_type]
          symm
          rw [← Finset.sum_subset (Finset.subset_univ (K.box c))]
          · refine Finset.sum_congr rfl fun x hxc => ?_
            have hxL : x ∈ K.large c := hbox_large hxc
            have hM_x : ∀ i : Fin 2,
                (M (x, i) (x, i)).re =
                  (p.Γ (x, i) (x, i)).re - ((Pair.ballKernel d L R χ) (x, i) (x, i)).re := by
              intro i
              simp [M, Pair.block, hxL]
            simp only [w_orb, hxc, ↓reduceIte, hM_x, ← Finset.mul_sum, Finset.sum_sub_distrib,
              ballKernel_site_diag_re hR hχ_unit x]
            dsimp only [ρ₀, ρ]; ring
          · intro x _ hxc; simp [w_orb, hxc]
        have habs := (abs_le.mp (abs_weighted_diag_le_matTraceNorm M w_orb hw_abs)).1
        rw [← hdiag_eq] at habs
        linarith
    · by_cases hemp_c : p.emptyAt Ω R η (K.large c)
      · have hnot_bad : ¬p.badAt Ω R η (K.large c) := fun hb_c => hb_c.2 hemp_c
        simp only [hnot_bad, ↓reduceIte, sub_zero]
        have hρ_box : ∑ x ∈ K.box c, W_z x * ρ x ≤ η := by
          calc
            ∑ x ∈ K.box c, W_z x * ρ x ≤ ∑ x ∈ K.box c, ρ x :=
              Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hρ_nn x) (hW_le1 x)
            _ ≤ p.localTrace (K.large c) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbox_large fun x _ _ => hρ_nn x
            _ ≤ η := hemp_c.2
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        by_cases hc1 : c ∈ K.inside Y₁
        · simp only [hc1, hemp_c, and_self, ↓reduceIte]
          have hlo1 : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) ≤
              ∑ x ∈ K.box c, W_z x * ρ₀ := by
            calc
              (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c)
                = ∑ _x ∈ K.box c, (1 / (2 : ℝ) ^ d.toNat) * ρ₀ := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    dsimp only [ρ₀, vol]; ring
              _ ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
                  Finset.sum_le_sum fun x hx =>
                    mul_le_mul_of_nonneg_right (hW_on_Y₁ x ((Finset.mem_filter.mp hc1).2 hx))
                      hρ₀_pos.le
          linarith
        · simp only [hc1, false_and, ↓reduceIte]
          have hlo0 : 0 ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hW_nn x) hρ₀_pos.le
          linarith
      · have hbad_c : p.badAt Ω R η (K.large c) := ⟨hfull_c, hemp_c⟩
        simp only [hemp_c, and_false, ↓reduceIte, hbad_c, zero_sub]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hlo0 : 0 ≤ ∑ x ∈ K.box c, W_z x * ρ₀ :=
          Finset.sum_nonneg fun x _ => mul_nonneg (hW_nn x) hρ₀_pos.le
        have hρ_box : ∑ x ∈ K.box c, W_z x * ρ x ≤ p.localTrace (K.large c) := by
          calc
            ∑ x ∈ K.box c, W_z x * ρ x ≤ ∑ x ∈ K.box c, ρ x :=
              Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (hρ_nn x) (hW_le1 x)
            _ ≤ p.localTrace (K.large c) :=
              Finset.sum_le_sum_of_subset_of_nonneg hbox_large fun x _ _ => hρ_nn x
        linarith
  have hsum_U := Finset.sum_le_sum hper_cell
  rw [← hpart_U] at hsum_U
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_U
  open Classical in
  have hemp_sum_eq :
      (∑ c ∈ U_ins,
        if c ∈ K.inside Y₁ ∧ p.emptyAt Ω R η (K.large c) then
          (rhoStarConst d / (2 : ℝ) ^ d.toNat) * vol d R (K.box c) else 0) =
      (rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.rawEmptyVolume η p Ω Y₁ := by
    unfold Cells.rawEmptyVolume
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_subset hY₁_sub_U]
    · refine Finset.sum_congr rfl fun c hc1 => ?_
      by_cases he : p.emptyAt Ω R η (K.large c) <;> simp [hc1, he]
    · intro c _ hc1; simp [hc1]
  open Classical in
  have hbad_sum_le :
      (∑ c ∈ U_ins, if p.badAt Ω R η (K.large c) then 1 + p.localTrace (K.large c) else 0) ≤
      ∑ a ∈ N₁, K.rawBadCharge η p Ω (enlarged d L q a) := by
    let g_bad : Sites d L → ℝ := fun c =>
      if p.badAt Ω R η (K.large c) then 1 + p.localTrace (K.large c) else 0
    have hg_nn : ∀ c, 0 ≤ g_bad c := fun c => by
      dsimp only [g_bad]
      split_ifs
      · have := (pair_localTrace_nonneg_le p (K.large c)).1; positivity
      · exact le_rfl
    have hbiU_gen : ∀ S : Finset (Sites d L),
        (∑ c ∈ S.biUnion (fun a => K.inside (enlarged d L q a)), g_bad c) ≤
          ∑ a ∈ S, ∑ c ∈ K.inside (enlarged d L q a), g_bad c := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        calc
          ∑ c ∈ K.inside (enlarged d L q a) ∪ S.biUnion (fun a' => K.inside (enlarged d L q a')),
              g_bad c
            ≤ (∑ c ∈ K.inside (enlarged d L q a), g_bad c) +
                ∑ c ∈ S.biUnion (fun a' => K.inside (enlarged d L q a')), g_bad c := by
              have hu := Finset.sum_union_inter (s₁ := K.inside (enlarged d L q a))
                (s₂ := S.biUnion (fun a' => K.inside (enlarged d L q a'))) (f := g_bad)
              have hint_nn : 0 ≤ ∑ c ∈ K.inside (enlarged d L q a) ∩
                  S.biUnion (fun a' => K.inside (enlarged d L q a')), g_bad c :=
                Finset.sum_nonneg fun c _ => hg_nn c
              linarith
          _ ≤ (∑ c ∈ K.inside (enlarged d L q a), g_bad c) +
                ∑ a' ∈ S, ∑ c ∈ K.inside (enlarged d L q a'), g_bad c :=
              add_le_add le_rfl ih
    exact hbiU_gen N₁
  have hU_card_le : (U_ins.card : ℝ) * η ≤ (40 / w) ^ d.toNat * η * s₁ ^ d.toNat := by
    have hY₂_card : (Y₂.card : ℝ) ≤ (5 * (q : ℝ)) ^ d.toNat := by
      have hnat : Y₂.card ≤ (5 * q) ^ d.toNat := by
        calc
          Y₂.card ≤ ∑ a ∈ enlargedCorners d L q 2 z, (cube q a).card := Finset.card_biUnion_le
          _ ≤ ∑ _a ∈ enlargedCorners d L q 2 z, q ^ d.toNat :=
              Finset.sum_le_sum fun a _ => by rw [cube_card_eq_of_le hqL]
          _ = (enlargedCorners d L q 2 z).card * q ^ d.toNat := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 5 ^ d.toNat * q ^ d.toNat :=
              Nat.mul_le_mul_right _ (by simpa using enlargedCorners_card_le D.positive D.divides 2 hz)
          _ = (5 * q) ^ d.toNat := (Nat.mul_pow 5 q d.toNat).symm
      exact_mod_cast hnat
    have hU_le : (U_ins.card : ℝ) ≤ (40 / w) ^ d.toNat * s₁ ^ d.toNat := by
      calc
        (U_ins.card : ℝ) ≤ ((K.inside Y₂).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hU_sub_Y₂)
        _ ≤ (8 / (w * R)) ^ d.toNat * (Y₂.card : ℝ) := cells_inside_card_le hw0 hR K Y₂
        _ ≤ (8 / (w * R)) ^ d.toNat * (5 * (q : ℝ)) ^ d.toNat :=
          mul_le_mul_of_nonneg_left hY₂_card (by positivity)
        _ = (40 / w) ^ d.toNat * s₁ ^ d.toNat := by
          dsimp only [s₁]
          rw [← mul_pow]
          field_simp [hw0.ne', hR.ne']
          ring
    have hm := mul_le_mul_of_nonneg_right hU_le hη
    linarith [show (40 / w) ^ d.toNat * s₁ ^ d.toNat * η =
      (40 / w) ^ d.toNat * η * s₁ ^ d.toNat by ring]
  rw [hemp_sum_eq] at hsum_U
  have hcomb : (rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.rawEmptyVolume η p Ω Y₁ ≤
      3 ^ d.toNat * b * rhoStarConst d * s₁ ^ d.toNat +
        (40 / w) ^ d.toNat * η * s₁ ^ d.toNat +
        (∑ a ∈ N₁, K.rawBadCharge η p Ω (enlarged d L q a)) := by
    linarith
  have hfactor_pos : 0 < (2 : ℝ) ^ d.toNat / rhoStarConst d := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcomb hfactor_pos.le
  have hcancel_lhs : ((2 : ℝ) ^ d.toNat / rhoStarConst d) *
      ((rhoStarConst d / (2 : ℝ) ^ d.toNat) * K.rawEmptyVolume η p Ω Y₁) =
      K.rawEmptyVolume η p Ω Y₁ := by
    field_simp [hρ_pos.ne']
  rw [hcancel_lhs] at hmul
  refine hmul.trans (le_of_eq ?_)
  field_simp [hρ_pos.ne']
  ring

end WeakExchange.Outside
