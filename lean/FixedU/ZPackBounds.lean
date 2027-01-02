-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ZPackLocal
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open Filter Topology HubbardCoexistence HubbardCoexistence.Phys HubbardFerro WeakExchange
open scoped BigOperators InnerProductSpace

/-! # Finite-volume uniform, empty-sector, and vacancy-filling bounds for `Perturbation` -/

/-- Ground energy per site of `Z.ham J L` with `h` holes (`L^d - h` electrons). -/
def rawZ {d : Dim} (Z : Perturbation d) (J : ℝ) (L h : ℕ) : ℝ :=
  if _ : L = 0 then 0 else
    haveI : NeZero L := ⟨by assumption⟩
    Z.F J L h / (torusSites d L : ℝ)

section BasicRawZ

variable {d : Dim} (Z : Perturbation d) (J : ℝ)

lemma rawZ_eq (L h : ℕ) [NeZero L] :
    rawZ Z J L h = Z.F J L h / (torusSites d L : ℝ) := by
  simp only [rawZ, dite_eq_right (NeZero.ne L)]

lemma excess_eq_rawZ (L h : ℕ) [NeZero L] :
    Z.excess J L h =
      rawZ Z J L h - rawZ Z J L 0 + 2 * d.toReal * holeDensity d L h := by
  simp only [Perturbation.excess, rawZ, dite_eq_right (NeZero.ne L),
    HubbardCoexistence.excessY, holeDensity]
  ring

lemma torusSites_pos (d : Dim) (L : ℕ) [NeZero L] :
    (0 : ℝ) < (torusSites d L : ℝ) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  unfold torusSites
  push_cast
  exact pow_pos hL d.toNat

end BasicRawZ

/-! ### Moment and support consequences of `Perturbation.Admissible` -/

section Moments

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J C₀ ε : ℝ}

omit [NeZero L] in
lemma supported_nonempty {r : ℕ} {S : SetOfSites d L}
    (h : Perturbation.Supported (d := d) r S) : S.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := h.2.nonempty
  exact ⟨x, hx⟩

lemma first_empty_eq_zero (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) : Z.first (∅ : SetOfSites d L) = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := supported_nonempty (((hA.2.2 L hL ht).1 ∅).2.2.1 hne)
  exact Finset.notMem_empty x hx

lemma rest_empty_eq_zero (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) : Z.rest (∅ : SetOfSites d L) = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := supported_nonempty (((hA.2.2 L hL ht).1 ∅).2.2.2.1 hne)
  exact Finset.notMem_empty x hx

lemma term_empty_eq_zero (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) : Z.term (∅ : SetOfSites d L) = 0 := by
  rw [Perturbation.term, first_empty_eq_zero hA hL ht, rest_empty_eq_zero hA hL ht, add_zero]

lemma term_nonempty_of_ne_zero (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) {S : SetOfSites d L} (hne : Z.term S ≠ 0) : S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact hne (term_empty_eq_zero hA hL ht)

lemma onorm_add_le (A B : Op d L) :
    onorm (d := d) (A + B) ≤ onorm (d := d) A + onorm (d := d) B := by
  refine onorm_le_of_bound (A + B) (add_nonneg (norm_nonneg _) (norm_nonneg _)) fun ψ => ?_
  rw [LinearMap.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((LinearMap.toContinuousLinearMap A).le_opNorm ψ)
    ((LinearMap.toContinuousLinearMap B).le_opNorm ψ))

lemma onorm_term_le (Z : Perturbation d) (S : SetOfSites d L) :
    onorm (d := d) (Z.term S) ≤ onorm (d := d) (Z.first S) + onorm (d := d) (Z.rest S) :=
  onorm_add_le _ _

theorem term_moment (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (Z.term S) else 0) ≤
      (shortFactor d C₀ + ε) * J := by
  calc ∑ S : SetOfSites d L, (if x ∈ S then onorm (d := d) (Z.term S) else 0)
      ≤ ∑ S : SetOfSites d L,
          ((if x ∈ S then onorm (d := d) (Z.first S) else 0) +
           (if x ∈ S then onorm (d := d) (Z.rest S) else 0)) := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hx : x ∈ S
        · simp [hx, onorm_term_le]
        · simp [hx]
    _ = (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (Z.first S) else 0) +
        (∑ S : SetOfSites d L, if x ∈ S then onorm (d := d) (Z.rest S) else 0) :=
        Finset.sum_add_distrib
    _ ≤ shortFactor d C₀ * J + ε * J :=
        add_le_add (short_moment hA hL ht hj hc x) (tail_moment hA hL ht x)
    _ = (shortFactor d C₀ + ε) * J := by ring

theorem term_card_moment (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (x : V d L) :
    (∑ S : SetOfSites d L, if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.term S) else 0) ≤
      (3 * shortFactor d C₀ + ε) * J := by
  have hfirst : (∑ S : SetOfSites d L,
        if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.first S) else 0) ≤
      3 * (shortFactor d C₀ * J) := by
    calc (∑ S : SetOfSites d L, if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.first S) else 0)
        ≤ ∑ S : SetOfSites d L, 3 * (if x ∈ S then onorm (d := d) (Z.first S) else 0) := by
          refine Finset.sum_le_sum fun S _ => ?_
          by_cases hx : x ∈ S
          · rw [ite_eq_left hx, ite_eq_left hx]
            by_cases h0 : Z.first S = 0
            · simp [h0, onorm]
            · have hcard : S.card ≤ 3 :=
                (((hA.2.2 L hL ht).1 S).2.2.1 h0).1.trans (min_le_left 3 Z.range)
              have hcardR : (S.card : ℝ) ≤ 3 := by exact_mod_cast hcard
              exact mul_le_mul_of_nonneg_right hcardR (norm_nonneg _)
          · simp [hx]
      _ = 3 * ∑ S : SetOfSites d L, (if x ∈ S then onorm (d := d) (Z.first S) else 0) := by
          rw [← Finset.mul_sum]
      _ ≤ 3 * (shortFactor d C₀ * J) :=
          mul_le_mul_of_nonneg_left (short_moment hA hL ht hj hc x) (by norm_num)
  have hrest : (∑ S : SetOfSites d L,
        if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.rest S) else 0) ≤ ε * J := by
    refine le_trans ?_ ((hA.2.2 L hL ht).2 x)
    refine Finset.sum_le_sum fun S _ => ?_
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, ite_eq_left hx]
      have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩
      have hpow : (S.card : ℝ) ^ 1 ≤ (S.card : ℝ) ^ 4 :=
        pow_le_pow_right₀ h1 (by omega)
      rw [pow_one] at hpow
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    · simp [hx]
  calc (∑ S : SetOfSites d L, if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.term S) else 0)
      ≤ ∑ S : SetOfSites d L,
          ((if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.first S) else 0) +
           (if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.rest S) else 0)) := by
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hx : x ∈ S
        · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx, ← mul_add]
          exact mul_le_mul_of_nonneg_left (onorm_term_le Z S) (Nat.cast_nonneg _)
        · simp [hx]
    _ = (∑ S : SetOfSites d L, if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.first S) else 0) +
        (∑ S : SetOfSites d L, if x ∈ S then (S.card : ℝ) * onorm (d := d) (Z.rest S) else 0) :=
        Finset.sum_add_distrib
    _ ≤ 3 * (shortFactor d C₀ * J) + ε * J := add_le_add hfirst hrest
    _ = (3 * shortFactor d C₀ + ε) * J := by ring

/-- Bounding a partial sum of `|expect (Z.term S) ψ|` over all `S` disjoint from `K`
by the complement `Kᶜ`. -/
theorem sum_abs_term_disjoint_le (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    (K : SetOfSites d L) {ψ : Vec d L} (h1 : ‖ψ‖ = 1) :
    (∑ S : SetOfSites d L, if Disjoint S K then |expect (Z.term S) ψ| else 0) ≤
      (shortFactor d C₀ + ε) * J * (Kᶜ.card : ℝ) := by
  have hts := touch_sum Kᶜ (fun S : SetOfSites d L => onorm (d := d) (Z.term S))
    ((shortFactor d C₀ + ε) * J) (fun _ => norm_nonneg _)
    (fun x _ => term_moment hA hL ht hj hc x)
  refine le_trans ?_ hts
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hdK : Disjoint S K
  · rw [ite_eq_left hdK]
    by_cases h0 : Z.term S = 0
    · simp only [h0, expect, LinearMap.zero_apply, inner_zero_right, Complex.zero_re, abs_zero]
      split_ifs <;> [exact le_rfl; exact norm_nonneg _]
    · obtain ⟨x, hxS⟩ := term_nonempty_of_ne_zero hA hL ht h0
      have hxKc : x ∈ Kᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hdK hxS)
      have hnd : ¬Disjoint S Kᶜ := Finset.not_disjoint_iff.mpr ⟨x, hxS, hxKc⟩
      rw [ite_eq_right hnd]
      have hu := unit_cost (Z.term S) ψ
      rwa [h1, one_pow, mul_one] at hu
  · rw [ite_eq_right hdK]
    split_ifs <;> [exact le_rfl; exact norm_nonneg _]

end Moments

/-! ### Uniform energy per site bound -/

def zBulkBound (d : Dim) (J C₀ ε : ℝ) : ℝ :=
  2 * (d.toNat : ℝ) * (2 + 7 * J) + (shortFactor d C₀ + ε) * J

lemma zBulkBound_nonneg (d : Dim) {J C₀ ε : ℝ} (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    0 ≤ zBulkBound d J C₀ ε := by
  have hsf : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
  unfold zBulkBound
  positivity

section BulkAndFill

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J C₀ ε : ℝ}

lemma expect_sum_op {α : Type*} (I : Finset α) (f : α → Op d L) (ψ : Vec d L) :
    expect (∑ i ∈ I, f i) ψ = ∑ i ∈ I, expect (f i) ψ := by
  unfold expect
  rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]

lemma torus_directed_edges_le (d : Dim) (L : ℕ) [NeZero L] :
    (∑ u : V d L, ∑ v : V d L,
      if (torusGraph d.toNat L).Adj u v then (1 : ℝ) else 0) ≤
    2 * (d.toNat : ℝ) * (torusSites d L : ℝ) := by
  calc (∑ u : V d L, ∑ v : V d L,
          if (torusGraph d.toNat L).Adj u v then (1 : ℝ) else 0)
      ≤ ∑ _u : V d L, (2 * (d.toNat : ℝ)) := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Finset.sum_boole]
        have hdeg := torus_degLe d.toNat L u
        have hcast : ((Finset.univ.filter fun y => (torusGraph d.toNat L).Adj u y).card : ℝ) ≤
            ((2 * d.toNat : ℕ) : ℝ) := by exact_mod_cast hdeg
        push_cast at hcast
        exact hcast
    _ = 2 * (d.toNat : ℝ) * (torusSites d L : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul, mul_comm]; rfl

theorem abs_expect_ham_le (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    {ψ : Vec d L} (hψ : ψ ∈ projectedSpace (V d L)) (h1 : ‖ψ‖ = 1) :
    |expect (Z.ham J L) ψ| ≤ zBulkBound d J C₀ ε * (torusSites d L : ℝ) := by
  have hham : expect (Z.ham J L) ψ =
      expect (tJOp (torusGraph d.toNat L) J) ψ + expect (Z.total L) ψ := by
    unfold Perturbation.ham expect
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  have htJ : |expect (tJOp (torusGraph d.toNat L) J) ψ| ≤
      2 * (d.toNat : ℝ) * (2 + 7 * J) * (torusSites d L : ℝ) := by
    have heq : expect (tJOp (torusGraph d.toNat L) J) ψ =
        ∑ u : V d L, ∑ v : V d L,
          if (torusGraph d.toNat L).Adj u v then
            expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ else 0 := by
      unfold expect
      rw [tJOp_eq_sum_rawBondTJ _ J hψ, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [heq]
    calc |∑ u : V d L, ∑ v : V d L,
            if (torusGraph d.toNat L).Adj u v then
              expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ else 0|
        ≤ ∑ u : V d L, ∑ v : V d L,
            if (torusGraph d.toNat L).Adj u v then (2 + 7 * J) else 0 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          by_cases hadj : (torusGraph d.toNat L).Adj u v
          · rw [ite_eq_left hadj, ite_eq_left hadj]
            have hu := unit_cost (compress (d := d) (rawBondTJ (d := d) J u v)) ψ
            rw [h1, one_pow, mul_one] at hu
            exact hu.trans (onorm_compress_rawBondTJ_le hj.le u v)
          · simp [hadj]
      _ = (2 + 7 * J) * ∑ u : V d L, ∑ v : V d L,
            if (torusGraph d.toNat L).Adj u v then (1 : ℝ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
      _ ≤ (2 + 7 * J) * (2 * (d.toNat : ℝ) * (torusSites d L : ℝ)) :=
          mul_le_mul_of_nonneg_left (torus_directed_edges_le d L) (by positivity)
      _ = 2 * (d.toNat : ℝ) * (2 + 7 * J) * (torusSites d L : ℝ) := by ring
  have hZ : |expect (Z.total L) ψ| ≤ (shortFactor d C₀ + ε) * J * (torusSites d L : ℝ) := by
    unfold Perturbation.total
    rw [expect_sum_op]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdisj := sum_abs_term_disjoint_le hA hL ht hj hc (∅ : SetOfSites d L) h1
    simp only [Finset.disjoint_empty_right, ite_true, Finset.compl_empty,
      Finset.card_univ, card_site] at hdisj
    simpa only [torusSites] using hdisj
  rw [hham]
  refine (abs_add_le _ _).trans ((add_le_add htJ hZ).trans (le_of_eq ?_))
  unfold zBulkBound
  ring

theorem abs_rawZ_le (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (h : ℕ) :
    |rawZ Z J L h| ≤ zBulkBound d J C₀ ε := by
  obtain ⟨ψ, hψ, h1, hF⟩ := exists_groundVector (Z.ham J L) _ (projected_nonzero d L h)
  change expect (Z.ham J L) ψ = Z.F J L h at hF
  have hN := torusSites_pos d L
  rw [rawZ_eq, ← hF, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  exact abs_expect_ham_le hA hL ht hj hc hψ.1 h1

/-! ### Single-vacancy filling inequality for `Z.F` and `rawZ` -/

def zFillCost (d : Dim) (J C₀ ε : ℝ) : ℝ :=
  16 * (d.toNat : ℝ) * (2 + 7 * J) + 2 * (3 * shortFactor d C₀ + ε) * J

lemma zFillCost_nonneg (d : Dim) {J C₀ ε : ℝ} (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε) :
    0 ≤ zFillCost d J C₀ ε := by
  have hsf : 0 ≤ shortFactor d C₀ := by unfold shortFactor; positivity
  unfold zFillCost
  positivity

theorem zF_fill_one (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    {h : ℕ} (hh : h + 1 ≤ torusSites d L) :
    Z.F J L h ≤ Z.F J L (h + 1) + zFillCost d J C₀ ε := by
  obtain ⟨ψ, hψ, h1, hF⟩ := exists_groundVector (Z.ham J L) _ (projected_nonzero d L (h + 1))
  change expect (Z.ham J L) ψ = Z.F J L (h + 1) at hF
  have hh1_pos : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by positivity
  have hsum_vac : ∑ x : V d L, vacancyMean (d := d) ψ x = ((h + 1 : ℕ) : ℝ) := by
    rw [sum_vacancyMean_sectorP hh hψ, h1, one_pow, mul_one]
  have hlow : ((h + 1 : ℕ) : ℝ) * Z.F J L h ≤
      ∑ x : V d L, expect (Z.ham J L) (fillAt (d := d) x ψ) := by
    calc ((h + 1 : ℕ) : ℝ) * Z.F J L h
        = Z.F J L h * ∑ x : V d L, ‖fillAt (d := d) x ψ‖ ^ 2 := by
          rw [mul_comm, ← hsum_vac]
          congr 1
          exact Finset.sum_congr rfl fun x _ => (norm_sq_fillAt x hψ.1).symm
      _ = ∑ x : V d L, Z.F J L h * ‖fillAt (d := d) x ψ‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ x : V d L, expect (Z.ham J L) (fillAt (d := d) x ψ) :=
          Finset.sum_le_sum fun x _ => lower_homogeneous (Z.ham J L) (fillAt_mem_sectorP x hh hψ)
  have hsplit_ham : ∀ χ : Vec d L,
      expect (Z.ham J L) χ =
        expect (tJOp (torusGraph d.toNat L) J) χ + expect (Z.total L) χ := fun χ => by
    unfold Perturbation.ham expect
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  simp_rw [hsplit_ham] at hlow
  rw [Finset.sum_add_distrib] at hlow
  -- Bound the `tJOp` sum
  let G := torusGraph d.toNat L
  have htJ_step : (∑ x : V d L, expect (tJOp G J) (fillAt (d := d) x ψ)) -
      ((h + 1 : ℕ) : ℝ) * expect (tJOp G J) ψ ≤
      16 * (d.toNat : ℝ) * (2 + 7 * J) * ((h + 1 : ℕ) : ℝ) := by
    have hexp_tJ : ∀ χ : Vec d L, χ ∈ projectedSpace (V d L) →
        expect (tJOp G J) χ =
          ∑ u : V d L, ∑ v : V d L,
            if G.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) χ else 0 := by
      intro χ hχ
      unfold expect
      rw [tJOp_eq_sum_rawBondTJ G J hχ, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hexp_tJ ψ hψ.1]
    have hfill_tJ : ∑ x : V d L, expect (tJOp G J) (fillAt (d := d) x ψ) =
        ∑ u : V d L, ∑ v : V d L,
          if G.Adj u v then
            ∑ x : V d L, expect (compress (d := d) (rawBondTJ (d := d) J u v))
              (fillAt (d := d) x ψ)
          else 0 := by
      simp_rw [fun x => hexp_tJ (fillAt (d := d) x ψ) (fillAt_mem_sectorP x hh hψ).1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [hfill_tJ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hbond : ∀ u v : V d L,
        (if G.Adj u v then
          ∑ x : V d L, expect (compress (d := d) (rawBondTJ (d := d) J u v))
            (fillAt (d := d) x ψ) else 0) -
        ((h + 1 : ℕ) : ℝ) *
          (if G.Adj u v then
            expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ else 0) ≤
        if G.Adj u v then
          4 * (2 + 7 * J) * (vacancyMean (d := d) ψ u + vacancyMean (d := d) ψ v) else 0 := by
      intro u v
      by_cases hadj : G.Adj u v
      · simp only [hadj, ite_true]
        have hs := sum_expect_fillAt_sub_le (LocalOn.rawBondTJ_mem (d := d) J u v)
          (BlockLocal.rawBondTJ_mem (d := d) J u v) hh hψ
        have hcard2 : (({u, v} : SetOfSites d L).card : ℝ) ≤ 2 := by
          exact_mod_cast Finset.card_le_two
        have hsum_uv : ∑ y ∈ ({u, v} : SetOfSites d L), vacancyMean (d := d) ψ y =
            vacancyMean (d := d) ψ u + vacancyMean (d := d) ψ v :=
          Finset.sum_pair hadj.ne
        have hon := onorm_compress_rawBondTJ_le (d := d) hj.le u v
        have hv_nn : 0 ≤ vacancyMean (d := d) ψ u + vacancyMean (d := d) ψ v :=
          add_nonneg (vacancy_nonneg ψ u) (vacancy_nonneg ψ v)
        rw [hsum_uv] at hs
        calc _ ≤ 2 * (({u, v} : SetOfSites d L).card : ℝ) *
                onorm (d := d) (compress (d := d) (rawBondTJ (d := d) J u v)) *
                (vacancyMean (d := d) ψ u + vacancyMean (d := d) ψ v) := hs
          _ ≤ 2 * 2 * (2 + 7 * J) *
                (vacancyMean (d := d) ψ u + vacancyMean (d := d) ψ v) := by
              refine mul_le_mul_of_nonneg_right ?_ hv_nn
              have h1' : 2 * (({u, v} : SetOfSites d L).card : ℝ) ≤ 2 * 2 := by linarith
              exact mul_le_mul h1' hon (norm_nonneg _) (by norm_num)
          _ = 4 * (2 + 7 * J) * (vacancyMean (d := d) ψ u + vacancyMean (d := d) ψ v) := by ring
      · simp [hadj]
    calc ∑ u : V d L, (∑ v : V d L, (if G.Adj u v then
              ∑ x : V d L, expect (compress (d := d) (rawBondTJ (d := d) J u v))
                (fillAt (d := d) x ψ) else 0) -
            ((h + 1 : ℕ) : ℝ) * ∑ v : V d L, (if G.Adj u v then
              expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ else 0))
        = ∑ u : V d L, ∑ v : V d L,
            ((if G.Adj u v then
                ∑ x : V d L, expect (compress (d := d) (rawBondTJ (d := d) J u v))
                  (fillAt (d := d) x ψ) else 0) -
             ((h + 1 : ℕ) : ℝ) * (if G.Adj u v then
                expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ else 0)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ u : V d L, ∑ v : V d L,
            if G.Adj u v then
              4 * (2 + 7 * J) * (vacancyMean (d := d) ψ u + vacancyMean (d := d) ψ v) else 0 :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hbond u v
      _ = 4 * (2 + 7 * J) *
            ((∑ u : V d L, ∑ v : V d L, if G.Adj u v then vacancyMean (d := d) ψ u else 0) +
             (∑ u : V d L, ∑ v : V d L, if G.Adj u v then vacancyMean (d := d) ψ v else 0)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs <;> ring
      _ = 4 * (2 + 7 * J) *
            (2 * ∑ u : V d L, (∑ v : V d L, if G.Adj u v then (1 : ℝ) else 0) *
              vacancyMean (d := d) ψ u) := by
          congr 1
          have hs2 : (∑ u : V d L, ∑ v : V d L,
              if G.Adj u v then vacancyMean (d := d) ψ v else 0) =
              ∑ v : V d L, ∑ u : V d L, if G.Adj v u then vacancyMean (d := d) ψ v else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
              simp [G.adj_comm]
          rw [hs2]
          have hpull : ∀ u : V d L,
              (∑ v : V d L, if G.Adj u v then vacancyMean (d := d) ψ u else 0) =
                (∑ v : V d L, if G.Adj u v then (1 : ℝ) else 0) * vacancyMean (d := d) ψ u := by
            intro u
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> ring
          simp_rw [hpull]
          ring
      _ ≤ 4 * (2 + 7 * J) * (2 * ((2 * (d.toNat : ℝ)) * ∑ u : V d L, vacancyMean (d := d) ψ u)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (vacancy_nonneg ψ u)
          rw [Finset.sum_boole]
          have hdeg := torus_degLe d.toNat L u
          have hc' : ((Finset.univ.filter (G.Adj u)).card : ℝ) ≤ ((2 * d.toNat : ℕ) : ℝ) := by
            exact_mod_cast hdeg
          push_cast at hc'
          exact hc'
      _ = 16 * (d.toNat : ℝ) * (2 + 7 * J) * ((h + 1 : ℕ) : ℝ) := by
          rw [hsum_vac]; ring
  -- Bound the `Z.total L` sum
  have hZ_step : (∑ x : V d L, expect (Z.total L) (fillAt (d := d) x ψ)) -
      ((h + 1 : ℕ) : ℝ) * expect (Z.total L) ψ ≤
      2 * (3 * shortFactor d C₀ + ε) * J * ((h + 1 : ℕ) : ℝ) := by
    unfold Perturbation.total
    simp_rw [expect_sum_op]
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have htermS : ∀ S : SetOfSites d L,
        (∑ x : V d L, expect (Z.term S) (fillAt (d := d) x ψ)) -
          ((h + 1 : ℕ) : ℝ) * expect (Z.term S) ψ ≤
        2 * (S.card : ℝ) * onorm (d := d) (Z.term S) *
          ∑ y ∈ S, vacancyMean (d := d) ψ y := by
      intro S
      have heq_term : Z.term S =
          compress (d := d) (localTerm Z.short S + localTerm Z.tail S) := by
        rw [Perturbation.term, Perturbation.first, Perturbation.rest, compress_add]
      rw [heq_term]
      exact sum_expect_fillAt_sub_le
        ((LocalOn.of_recipe S Z.short).add (LocalOn.of_recipe S Z.tail))
        ((BlockLocal.of_recipe S Z.short).add (BlockLocal.of_recipe S Z.tail)) hh hψ
    calc ∑ S : SetOfSites d L,
          ((∑ x : V d L, expect (Z.term S) (fillAt (d := d) x ψ)) -
            ((h + 1 : ℕ) : ℝ) * expect (Z.term S) ψ)
        ≤ ∑ S : SetOfSites d L,
            2 * (S.card : ℝ) * onorm (d := d) (Z.term S) *
              ∑ y ∈ S, vacancyMean (d := d) ψ y :=
          Finset.sum_le_sum fun S _ => htermS S
      _ = 2 * ∑ y : V d L, vacancyMean (d := d) ψ y *
            (∑ S : SetOfSites d L,
              if y ∈ S then (S.card : ℝ) * onorm (d := d) (Z.term S) else 0) := by
          have hrew : ∀ S : SetOfSites d L,
              2 * (S.card : ℝ) * onorm (d := d) (Z.term S) *
                (∑ y ∈ S, vacancyMean (d := d) ψ y) =
              ∑ y : V d L, 2 * vacancyMean (d := d) ψ y *
                (if y ∈ S then (S.card : ℝ) * onorm (d := d) (Z.term S) else 0) := by
            intro S
            have hfilt : ∑ y ∈ S, vacancyMean (d := d) ψ y =
                ∑ y : V d L, if y ∈ S then vacancyMean (d := d) ψ y else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext; simp
            rw [hfilt, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          simp_rw [hrew]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ 2 * ∑ y : V d L, vacancyMean (d := d) ψ y * ((3 * shortFactor d C₀ + ε) * J) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (term_card_moment hA hL ht hj hc y) (vacancy_nonneg ψ y)
      _ = 2 * (3 * shortFactor d C₀ + ε) * J * ((h + 1 : ℕ) : ℝ) := by
          rw [← Finset.sum_mul, hsum_vac]; ring
  have htot : ((h + 1 : ℕ) : ℝ) * Z.F J L h ≤
      ((h + 1 : ℕ) : ℝ) * (Z.F J L (h + 1) + zFillCost d J C₀ ε) := by
    rw [← hF, hsplit_ham ψ]
    unfold zFillCost
    linarith [hlow, htJ_step, hZ_step]
  exact le_of_mul_le_mul_left htot hh1_pos

theorem zF_zero_le_add_fill (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    {h : ℕ} (hh : h ≤ torusSites d L) :
    Z.F J L 0 ≤ Z.F J L h + zFillCost d J C₀ ε * (h : ℝ) := by
  induction h with
  | zero => simp
  | succ k ih =>
    have h1 := ih (Nat.le_of_succ_le hh)
    have h2 := zF_fill_one hA hL ht hj hc hh
    push_cast
    linarith

theorem rawZ_zero_le_add_fill (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    {h : ℕ} (hh : h ≤ torusSites d L) :
    rawZ Z J L 0 ≤ rawZ Z J L h + zFillCost d J C₀ ε * holeDensity d L h := by
  have hN := torusSites_pos d L
  have h1 := div_le_div_of_nonneg_right (zF_zero_le_add_fill hA hL ht hj hc hh) hN.le
  rw [rawZ_eq, rawZ_eq, holeDensity]
  linarith [show (Z.F J L h + zFillCost d J C₀ ε * (h : ℝ)) / (torusSites d L : ℝ) =
    Z.F J L h / (torusSites d L : ℝ) +
      zFillCost d J C₀ ε * ((h : ℝ) / (torusSites d L : ℝ)) by ring]

end BulkAndFill

/-! ### Empty-sector (`δ = 1`) limit density and linear bound near `h = L^d` -/

/-- Constant coefficient of a shape polynomial (the sum of `c` over empty bilinear words `[]`). -/
def shapeConst {d : Dim} (sh : Shape d) : ℂ :=
  (sh.words.map fun term => if term.2.isEmpty then term.1 else 0).sum

/-- Constant coefficient per site of a recipe. -/
def recipeConst {d : Dim} (P : Recipe d) : ℂ :=
  (P.map shapeConst).sum

/-- Exact energy per site of `Z.ham J L` in the zero-electron (`h = L^d`) sector. -/
def emptyDensity {d : Dim} (Z : Perturbation d) : ℝ :=
  (recipeConst Z.short + recipeConst Z.tail).re

section EmptyEndpoint

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J C₀ ε : ℝ}

def noElectronOn (S : SetOfSites d L) (X : Occupation d L) : Prop :=
  ∀ y ∈ S, (y, (0 : Fin 2)) ∉ X ∧ (y, (1 : Fin 2)) ∉ X

instance (S : SetOfSites d L) : DecidablePred (noElectronOn (d := d) S) :=
  fun X => by unfold noElectronOn; infer_instance

def siteOccMean (ψ : Vec d L) (x : V d L) : ℝ :=
  ∑ X : Occupation d L, if (x, (0 : Fin 2)) ∈ X ∨ (x, (1 : Fin 2)) ∈ X then ‖ψ X‖ ^ 2 else 0

lemma siteOccMean_nonneg (ψ : Vec d L) (x : V d L) : 0 ≤ siteOccMean (d := d) ψ x :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma sum_siteOccMean_sectorP {h : ℕ} (_hh : h ≤ torusSites d L)
    {ψ : Vec d L} (hψ : ψ ∈ sectorP d L h) (h1 : ‖ψ‖ = 1) :
    ∑ x : V d L, siteOccMean (d := d) ψ x = ((torusSites d L - h : ℕ) : ℝ) := by
  unfold siteOccMean
  rw [Finset.sum_comm]
  have hterm : ∀ X : Occupation d L,
      (∑ x : V d L, if (x, (0 : Fin 2)) ∈ X ∨ (x, (1 : Fin 2)) ∈ X then ‖ψ X‖ ^ 2 else 0) =
        ((torusSites d L - h : ℕ) : ℝ) * ‖ψ X‖ ^ 2 := by
    intro X
    by_cases h0 : ψ X = 0
    · simp [h0]
    have hnd : NoDouble X := by by_contra hn; exact h0 (hψ.1 X hn)
    have hcard : X.card = torusSites d L - h := by by_contra hc; exact h0 (hψ.2 X hc)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hbij : (Finset.univ.filter fun x : V d L =>
        (x, (0 : Fin 2)) ∈ X ∨ (x, (1 : Fin 2)) ∈ X).card = X.card := by
      symm
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases (by decide : ∀ σ : Fin 2, σ = 0 ∨ σ = 1) p.2 with hσ | hσ
        · exact Or.inl (hσ ▸ hp)
        · exact Or.inr (hσ ▸ hp)
      · intro p₁ hp₁ p₂ hp₂ heq
        refine Prod.ext heq ?_
        by_contra hne
        rcases (by decide : ∀ σ τ : Fin 2, σ ≠ τ → (σ = 0 ∧ τ = 1) ∨ (σ = 1 ∧ τ = 0))
          p₁.2 p₂.2 hne with ⟨h0', h1'⟩ | ⟨h1', h0'⟩
        · exact hnd p₁.1 ⟨by simpa [← h0'] using hp₁, by simpa [heq, ← h1'] using hp₂⟩
        · exact hnd p₁.1 ⟨by simpa [heq, ← h0'] using hp₂, by simpa [← h1'] using hp₁⟩
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with h0' | h1'
        · exact ⟨(x, 0), h0', rfl⟩
        · exact ⟨(x, 1), h1', rfl⟩
    rw [hbij, hcard]
  simp_rw [hterm, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, h1, one_pow, mul_one]

private lemma create_annihilate_of_notMem {a b : V d L × Fin 2} {X : Occupation d L}
    (ha : a ∉ X) (φ : Vec d L) : (create a * annihilate b) φ X = 0 := by
  by_cases hab : a = b
  · subst hab; rw [create_annihilate_self_apply, ite_eq_right ha]
  · rw [create_annihilate_apply hab, ite_eq_right fun h => ha h.1]

private lemma list_sum_apply_fock (l : List (Op d L)) (χ : Vec d L) (X : Occupation d L) :
    l.sum χ X = (l.map fun A => A χ X).sum := by
  induction l with
  | nil => simp
  | cons A l ih => simp [List.sum_cons, ih]

lemma realize_apply_of_noElectronOn {T : Finset (Offset d)} (x : V d L)
    (P : PolynomialOn d T) {S : SetOfSites d L} (hS : T.image (place (d := d) x) = S)
    {X : Occupation d L} (hno : noElectronOn (d := d) S X) (χ : Vec d L) :
    realize (d := d) x P χ X =
      ((P.map fun term => if term.2.isEmpty then term.1 else 0).sum) * χ X := by
  unfold realize
  dsimp only
  rw [list_sum_apply_fock, List.map_map]
  have hcongr : List.map ((fun A : Op d L => A χ X) ∘ fun term : ℂ × List (Orbital d T × Orbital d T) =>
      term.1 • (term.2.map fun ij => create (place (d := d) x ij.1.1.val, ij.1.2) *
        annihilate (place (d := d) x ij.2.1.val, ij.2.2)).prod) P =
      List.map (fun term : ℂ × List (Orbital d T × Orbital d T) =>
        (if term.2.isEmpty then term.1 else 0) * χ X) P := by
    refine List.map_congr_left fun term _ => ?_
    simp only [Function.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    cases hl : term.2 with
    | nil => simp
    | cons ij rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, zero_mul]
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      have hmemS : place (d := d) x ij.1.1.val ∈ S := by
        rw [← hS]; exact Finset.mem_image_of_mem _ ij.1.1.property
      have hnotX : (place (d := d) x ij.1.1.val, ij.1.2) ∉ X := by
        rcases (by decide : ∀ σ : Fin 2, σ = 0 ∨ σ = 1) ij.1.2 with hσ | hσ
        · rw [hσ]; exact (hno _ hmemS).1
        · rw [hσ]; exact (hno _ hmemS).2
      rw [create_annihilate_of_notMem hnotX, mul_zero]
  rw [hcongr]
  clear hcongr
  induction P with
  | nil => simp
  | cons t P ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, add_mul]

def localConst (P : Recipe d) (S : SetOfSites d L) : ℂ :=
  (P.map fun sh => ∑ x : V d L,
    if sh.sites.image (place (d := d) x) = S then shapeConst sh else 0).sum

lemma localTerm_apply_of_noElectronOn (P : Recipe d) (S : SetOfSites d L)
    {X : Occupation d L} (hno : noElectronOn (d := d) S X) (χ : Vec d L) :
    localTerm P S χ X = localConst P S * χ X := by
  unfold localTerm localConst
  rw [list_sum_apply_fock, List.map_map]
  have hcongr : List.map ((fun A : Op d L => A χ X) ∘ fun sh : Shape d =>
      ∑ x : V d L, if sh.sites.image (place (d := d) x) = S then
        realize (d := d) x sh.words else 0) P =
      List.map (fun sh : Shape d =>
        (∑ x : V d L, if sh.sites.image (place (d := d) x) = S then shapeConst sh else 0) *
          χ X) P := by
    refine List.map_congr_left fun sh _ => ?_
    simp only [Function.comp_apply, end_sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hS : sh.sites.image (place (d := d) x) = S
    · simp only [hS, ite_true]
      exact realize_apply_of_noElectronOn x sh.words hS hno χ
    · simp [hS]
  rw [hcongr]
  clear hcongr
  induction P with
  | nil => simp
  | cons sh P ih => simp [List.sum_cons, add_mul, ih]

lemma sum_localConst (P : Recipe d) :
    ∑ S : SetOfSites d L, localConst P S = (torusSites d L : ℂ) * recipeConst P := by
  unfold localConst recipeConst
  induction P with
  | nil => simp
  | cons sh P ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, mul_add]
    congr 1
    rw [Finset.sum_comm]
    have h1 : ∀ x : V d L,
        (∑ S : SetOfSites d L,
          if sh.sites.image (place (d := d) x) = S then shapeConst sh else 0) =
        shapeConst sh := fun x => by simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]
    rfl

/-- Scalar eigenvalue of `Z.term S` on states having no electrons in `S`. -/
def termConst (Z : Perturbation d) (S : SetOfSites d L) : ℂ :=
  localConst Z.short S + localConst Z.tail S

lemma sum_termConst_re :
    ∑ S : SetOfSites d L, (termConst (L := L) Z S).re =
      (torusSites d L : ℝ) * emptyDensity Z := by
  unfold termConst emptyDensity
  rw [← Complex.re_sum]
  have hsum : ∑ S : SetOfSites d L, (localConst Z.short S + localConst Z.tail S) =
      (torusSites d L : ℂ) * (recipeConst Z.short + recipeConst Z.tail) := by
    rw [Finset.sum_add_distrib, sum_localConst, sum_localConst, mul_add]
  rw [hsum]
  simp [Complex.mul_re]

lemma term_apply_of_noElectronOn (S : SetOfSites d L) {X : Occupation d L}
    (hnd : NoDouble X) (hno : noElectronOn (d := d) S X)
    {χ : Vec d L} (hχ : χ ∈ projectedSpace (V d L)) :
    Z.term S χ X = termConst Z S * χ X := by
  unfold Perturbation.term Perturbation.first Perturbation.rest compress termConst
  simp only [LinearMap.add_apply, PiLp.add_apply, Module.End.mul_apply,
    projectionOp_eq_self hχ]
  change (if NoDouble X then localTerm Z.short S χ X else 0) +
    (if NoDouble X then localTerm Z.tail S χ X else 0) = _
  rw [ite_eq_left hnd, ite_eq_left hnd,
    localTerm_apply_of_noElectronOn Z.short S hno χ,
    localTerm_apply_of_noElectronOn Z.tail S hno χ, add_mul]

lemma norm_termConst_le (S : SetOfSites d L) :
    ‖termConst (L := L) Z S‖ ≤ onorm (d := d) (Z.term S) := by
  let vac : Vec d L := EuclideanSpace.single (∅ : Occupation d L) (1 : ℂ)
  have hvac_proj : vac ∈ projectedSpace (V d L) := by
    intro X hnd
    have hne : X ≠ ∅ := fun h => hnd (h ▸ fun x hx => Finset.notMem_empty (x, 0) hx.1)
    simp [vac, hne]
  have hvac_norm : ‖vac‖ = 1 := by simp [vac]
  have hnd0 : NoDouble (∅ : Occupation d L) := fun x hx => Finset.notMem_empty (x, 0) hx.1
  have hno0 : noElectronOn (d := d) S ∅ :=
    fun y _ => ⟨Finset.notMem_empty (y, 0), Finset.notMem_empty (y, 1)⟩
  have happ : Z.term S vac ∅ = termConst Z S := by
    rw [term_apply_of_noElectronOn S hnd0 hno0 hvac_proj]
    simp [vac]
  have hcoord : ‖Z.term S vac ∅‖ ≤ ‖Z.term S vac‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (f := fun X : Occupation d L => ‖(Z.term S vac).ofLp X‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ (∅ : Occupation d L))
  calc ‖termConst (L := L) Z S‖
      = ‖Z.term S vac ∅‖ := by rw [happ]
    _ ≤ ‖Z.term S vac‖ := hcoord
    _ ≤ onorm (d := d) (Z.term S) * ‖vac‖ :=
        (LinearMap.toContinuousLinearMap (Z.term S)).le_opNorm vac
    _ = onorm (d := d) (Z.term S) := by rw [hvac_norm, mul_one]

/-- When `χ ∈ projectedSpace` is supported on configurations without electrons in `S`,
`Z.term S χ = termConst Z S • χ`. -/
lemma term_eq_smul_of_supp_noElectron (S : SetOfSites d L) {χ : Vec d L}
    (hχ : χ ∈ projectedSpace (V d L))
    (hsupp : ∀ X : Occupation d L, ¬noElectronOn (d := d) S X → χ X = 0) :
    Z.term S χ = termConst Z S • χ := by
  ext X
  rw [PiLp.smul_apply, smul_eq_mul]
  by_cases hnd : NoDouble X
  swap
  · unfold Perturbation.term Perturbation.first Perturbation.rest compress
    simp only [LinearMap.add_apply, PiLp.add_apply, Module.End.mul_apply]
    change (if NoDouble X then _ else 0) + (if NoDouble X then _ else 0) = _
    simp [hnd, hχ X hnd]
  by_cases hno : noElectronOn (d := d) S X
  · exact term_apply_of_noElectronOn S hnd hno hχ
  · rw [hsupp X hno, mul_zero]
    have hpart0 : Blocks.part (rawKey (d := d) S) (rawKey (d := d) S X) χ = 0 := by
      ext Y
      rw [Blocks.part_apply]
      by_cases hk : rawKey (d := d) S Y = rawKey (d := d) S X
      swap
      · simp [hk]
      rw [ite_eq_left hk]
      by_cases hndY : NoDouble Y
      swap
      · exact hχ Y hndY
      by_cases hnoY : noElectronOn (d := d) S Y
      swap
      · exact hsupp Y hnoY
      exfalso
      rw [keys_equal S Y hndY, keys_equal S X hnd] at hk
      have hset : vacant (d := d) Y \ S = vacant (d := d) X \ S := congrArg Prod.fst hk
      have hset_card : (vacant (d := d) Y \ S).card = (vacant (d := d) X \ S).card :=
        congrArg Finset.card hset
      have hcard : (vacant (d := d) Y).card = (vacant (d := d) X).card :=
        congrArg (fun p => p.2.val) hk
      have hsubY : S ⊆ vacant (d := d) Y := fun y hy => by
        simpa [vacant] using hnoY y hy
      have hY_split : (vacant (d := d) Y).card = (vacant (d := d) Y \ S).card + S.card := by
        rw [Finset.card_sdiff_add_card_eq_card hsubY]
      have hX_inter : (vacant (d := d) X ∩ S).card = S.card := by
        have h1 := Finset.card_sdiff_add_card_inter (vacant (d := d) X) S
        omega
      have hsubX : S ⊆ vacant (d := d) X := by
        have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hX_inter.ge
        intro y hy
        rw [← heq] at hy
        exact (Finset.mem_inter.mp hy).1
      apply hno
      intro y hy
      simpa [vacant] using hsubX hy
    unfold Perturbation.term Perturbation.first Perturbation.rest compress
    simp only [LinearMap.add_apply, PiLp.add_apply, Module.End.mul_apply,
      projectionOp_eq_self hχ]
    change (if NoDouble X then localTerm Z.short S χ X else 0) +
      (if NoDouble X then localTerm Z.tail S χ X else 0) = 0
    rw [ite_eq_left hnd, ite_eq_left hnd]
    have hb1 := congrArg (fun φ : Vec d L => φ X)
      (BlockLocal.of_recipe S Z.short (rawKey (d := d) S X) χ)
    have hb2 := congrArg (fun φ : Vec d L => φ X)
      (BlockLocal.of_recipe S Z.tail (rawKey (d := d) S X) χ)
    rw [hpart0, map_zero] at hb1 hb2
    have hz1 : localTerm Z.short S χ X = 0 := by simpa [Blocks.part_apply] using hb1.symm
    have hz2 : localTerm Z.tail S χ X = 0 := by simpa [Blocks.part_apply] using hb2.symm
    simp [hz1, hz2]

lemma abs_expect_term_sub_const_le (S : SetOfSites d L) {ψ : Vec d L}
    (hψ : ψ ∈ projectedSpace (V d L)) :
    |expect (Z.term S) ψ - (termConst Z S).re * ‖ψ‖ ^ 2| ≤
      2 * onorm (d := d) (Z.term S) * ∑ y ∈ S, siteOccMean (d := d) ψ y := by
  let χ : Vec d L := WithLp.toLp 2 fun X => if noElectronOn (d := d) S X then ψ X else 0
  have hχ_proj : χ ∈ projectedSpace (V d L) := by
    intro X hnd; simp [χ, hψ X hnd]
  have hχ_supp : ∀ X, ¬noElectronOn (d := d) S X → χ X = 0 := fun X h => by simp [χ, h]
  let rem := ψ - χ
  have hrem_proj : rem ∈ projectedSpace (V d L) := Submodule.sub_mem _ hψ hχ_proj
  have hrem_zero : ∀ X, noElectronOn (d := d) S X → rem X = 0 := fun X h => by
    change ψ X - (if noElectronOn (d := d) S X then ψ X else 0) = 0
    simp [h]
  let A' : Op d L := Z.term S - termConst Z S • (1 : Op d L)
  have hA'χ : A' χ = 0 := by
    change Z.term S χ - termConst Z S • χ = 0
    rw [term_eq_smul_of_supp_noElectron S hχ_proj hχ_supp, sub_self]
  have hA'rem_on : ∀ X, noElectronOn (d := d) S X → A' rem X = 0 := by
    intro X hno
    by_cases hnd : NoDouble X
    · change Z.term S rem X - termConst Z S * rem X = 0
      rw [term_apply_of_noElectronOn S hnd hno hrem_proj, sub_self]
    · unfold A' Perturbation.term Perturbation.first Perturbation.rest compress
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Module.End.one_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        Module.End.mul_apply]
      change ((if NoDouble X then _ else 0) + (if NoDouble X then _ else 0)) - _ * rem X = 0
      simp [hnd, hrem_zero X hno]
  have horth : ⟪χ, A' rem⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun X _ => ?_
    by_cases hno : noElectronOn (d := d) S X
    · simp [hA'rem_on X hno]
    · simp [hχ_supp X hno]
  have hsplit : ψ = χ + rem := (add_sub_cancel _ _).symm
  have hinner : ⟪ψ, A' ψ⟫_ℂ = ⟪rem, A' rem⟫_ℂ := by
    conv_lhs => rw [hsplit, map_add, hA'χ, zero_add, inner_add_left, horth, zero_add]
  have hre : (⟪ψ, A' ψ⟫_ℂ).re = expect (Z.term S) ψ - (termConst Z S).re * ‖ψ‖ ^ 2 := by
    unfold A' expect
    rw [LinearMap.sub_apply, inner_sub_right, LinearMap.smul_apply, Module.End.one_apply,
      inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.sub_re]
    congr 1
    simp [Complex.mul_re, ← Complex.ofReal_pow]
  have hrem_norm : ‖A' rem‖ ≤ 2 * onorm (d := d) (Z.term S) * ‖rem‖ := by
    change ‖Z.term S rem - termConst Z S • rem‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖Z.term S rem‖ ≤ onorm (d := d) (Z.term S) * ‖rem‖ :=
      (LinearMap.toContinuousLinearMap (Z.term S)).le_opNorm rem
    have h2 : ‖termConst Z S • rem‖ ≤ onorm (d := d) (Z.term S) * ‖rem‖ := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_termConst_le S) (norm_nonneg _)
    linarith
  have hrem_sq : ‖rem‖ ^ 2 ≤ ∑ y ∈ S, siteOccMean (d := d) ψ y := by
    rw [PiLp.norm_sq_eq_of_L2]
    unfold siteOccMean
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => ?_
    have hnn : ∀ y ∈ S,
        (0 : ℝ) ≤ if (y, (0 : Fin 2)) ∈ X ∨ (y, (1 : Fin 2)) ∈ X then ‖ψ X‖ ^ 2 else 0 :=
      fun _ _ => by split_ifs <;> positivity
    by_cases hno : noElectronOn (d := d) S X
    · rw [hrem_zero X hno, norm_zero, sq, zero_mul]
      exact Finset.sum_nonneg hnn
    · have hrem_eq : rem X = ψ X := by
        change ψ X - (if noElectronOn (d := d) S X then ψ X else 0) = ψ X
        simp [hno]
      rw [hrem_eq]
      unfold noElectronOn at hno
      push Not at hno
      obtain ⟨y, hyS, hy⟩ := hno
      have hor : (y, (0 : Fin 2)) ∈ X ∨ (y, (1 : Fin 2)) ∈ X := by
        by_cases h0 : (y, (0 : Fin 2)) ∈ X
        · exact Or.inl h0
        · exact Or.inr (hy h0)
      simpa [hor] using Finset.single_le_sum hnn hyS
  rw [← hre, hinner]
  calc |(⟪rem, A' rem⟫_ℂ).re|
      ≤ ‖rem‖ * ‖A' rem‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖rem‖ * (2 * onorm (d := d) (Z.term S) * ‖rem‖) :=
        mul_le_mul_of_nonneg_left hrem_norm (norm_nonneg _)
    _ = 2 * onorm (d := d) (Z.term S) * ‖rem‖ ^ 2 := by ring
    _ ≤ 2 * onorm (d := d) (Z.term S) * ∑ y ∈ S, siteOccMean (d := d) ψ y :=
        mul_le_mul_of_nonneg_left hrem_sq (mul_nonneg (by norm_num) (norm_nonneg _))

lemma blockLocal_apply_eq_zero_of_noElectron {S : SetOfSites d L} {A : Op d L}
    (hB : BlockLocal (d := d) S A) {χ : Vec d L}
    (hχ : χ ∈ projectedSpace (V d L))
    (hsupp : ∀ Y : Occupation d L, ¬noElectronOn (d := d) S Y → χ Y = 0)
    {X : Occupation d L} (hnd : NoDouble X) (hno : ¬noElectronOn (d := d) S X) :
    A χ X = 0 := by
  have hpart0 : Blocks.part (rawKey (d := d) S) (rawKey (d := d) S X) χ = 0 := by
    ext Y
    rw [Blocks.part_apply]
    by_cases hk : rawKey (d := d) S Y = rawKey (d := d) S X
    swap
    · simp [hk]
    rw [ite_eq_left hk]
    by_cases hndY : NoDouble Y
    swap
    · exact hχ Y hndY
    by_cases hnoY : noElectronOn (d := d) S Y
    swap
    · exact hsupp Y hnoY
    exfalso
    rw [keys_equal S Y hndY, keys_equal S X hnd] at hk
    have hset : vacant (d := d) Y \ S = vacant (d := d) X \ S := congrArg Prod.fst hk
    have hset_card := congrArg Finset.card hset
    have hcard : (vacant (d := d) Y).card = (vacant (d := d) X).card :=
      congrArg (fun p => p.2.val) hk
    have hsubY : S ⊆ vacant (d := d) Y := fun y hy => by simpa [vacant] using hnoY y hy
    have hY_split := Finset.card_sdiff_add_card_eq_card hsubY
    have h1 := Finset.card_sdiff_add_card_inter (vacant (d := d) X) S
    have hX_inter : (vacant (d := d) X ∩ S).card = S.card := by omega
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hX_inter.ge
    apply hno
    intro y hy
    rw [← heq] at hy
    simpa [vacant] using (Finset.mem_inter.mp hy).1
  have hb := congrArg (fun φ : Vec d L => φ X) (hB (rawKey (d := d) S X) χ)
  rw [hpart0, LinearMap.map_zero] at hb
  simpa [Blocks.part_apply] using hb.symm

lemma projectionOp_apply_fock (φ : Vec d L) (X : Occupation d L) :
    projectionOp (V d L) φ X = if NoDouble X then φ X else 0 := rfl

lemma abs_expect_compress_le_of_vanish {S : SetOfSites d L} {R : Op d L} {B : ℝ}
    (hB_nn : 0 ≤ B) (hBlock : BlockLocal (d := d) S R)
    (hvanish : ∀ (φ : Vec d L) (X : Occupation d L), noElectronOn (d := d) S X → R φ X = 0)
    (honorm : onorm (d := d) (compress (d := d) R) ≤ B)
    {ψ : Vec d L} (hψ : ψ ∈ projectedSpace (V d L)) :
    |expect (compress (d := d) R) ψ| ≤ B * ∑ y ∈ S, siteOccMean (d := d) ψ y := by
  let χ : Vec d L := WithLp.toLp 2 fun X => if noElectronOn (d := d) S X then ψ X else 0
  have hχ_proj : χ ∈ projectedSpace (V d L) := fun X hnd => by simp [χ, hψ X hnd]
  have hχ_supp : ∀ X, ¬noElectronOn (d := d) S X → χ X = 0 := fun X h => by simp [χ, h]
  let rem := ψ - χ
  have hrem_zero : ∀ X, noElectronOn (d := d) S X → rem X = 0 := fun X h => by
    change ψ X - (if noElectronOn (d := d) S X then ψ X else 0) = 0
    simp [h]
  let W := compress (d := d) R
  have hWχ : W χ = 0 := by
    ext X
    change W χ X = 0
    unfold W compress
    rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_eq_self hχ_proj,
      projectionOp_apply_fock]
    by_cases hnd : NoDouble X
    swap
    · simp [hnd]
    rw [ite_eq_left hnd]
    by_cases hno : noElectronOn (d := d) S X
    · exact hvanish χ X hno
    · exact blockLocal_apply_eq_zero_of_noElectron hBlock hχ_proj hχ_supp hnd hno
  have horth : ⟪χ, W rem⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun X _ => ?_
    by_cases hno : noElectronOn (d := d) S X
    · have hW0 : W rem X = 0 := by
        unfold W compress
        rw [Module.End.mul_apply, Module.End.mul_apply, projectionOp_apply_fock]
        split_ifs
        · exact hvanish _ X hno
        · rfl
      simp [hW0]
    · simp [hχ_supp X hno]
  have hsplit : ψ = χ + rem := (add_sub_cancel _ _).symm
  have hinner : ⟪ψ, W ψ⟫_ℂ = ⟪rem, W rem⟫_ℂ := by
    conv_lhs => rw [hsplit, map_add, hWχ, zero_add, inner_add_left, horth, zero_add]
  have hrem_sq : ‖rem‖ ^ 2 ≤ ∑ y ∈ S, siteOccMean (d := d) ψ y := by
    rw [PiLp.norm_sq_eq_of_L2]
    unfold siteOccMean
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun X _ => ?_
    have hnn : ∀ y ∈ S,
        (0 : ℝ) ≤ if (y, (0 : Fin 2)) ∈ X ∨ (y, (1 : Fin 2)) ∈ X then ‖ψ X‖ ^ 2 else 0 :=
      fun _ _ => by split_ifs <;> positivity
    by_cases hno : noElectronOn (d := d) S X
    · rw [hrem_zero X hno, norm_zero, sq, zero_mul]
      exact Finset.sum_nonneg hnn
    · have hrem_eq : rem X = ψ X := by
        change ψ X - (if noElectronOn (d := d) S X then ψ X else 0) = ψ X
        simp [hno]
      rw [hrem_eq]
      unfold noElectronOn at hno
      push Not at hno
      obtain ⟨y, hyS, hy⟩ := hno
      have hor : (y, (0 : Fin 2)) ∈ X ∨ (y, (1 : Fin 2)) ∈ X := by
        by_cases h0 : (y, (0 : Fin 2)) ∈ X
        · exact Or.inl h0
        · exact Or.inr (hy h0)
      simpa [hor] using Finset.single_le_sum (f := fun z : V d L =>
        if (z, (0 : Fin 2)) ∈ X ∨ (z, (1 : Fin 2)) ∈ X then ‖ψ X‖ ^ 2 else 0) hnn hyS
  unfold expect
  rw [hinner]
  have hcs := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm rem (W rem))
  have hop := ((LinearMap.toContinuousLinearMap W).le_opNorm rem).trans
    (mul_le_mul_of_nonneg_right honorm (norm_nonneg rem))
  calc |(⟪rem, W rem⟫_ℂ).re|
      ≤ ‖rem‖ * (B * ‖rem‖) :=
        hcs.trans (mul_le_mul_of_nonneg_left hop (norm_nonneg _))
    _ = B * ‖rem‖ ^ 2 := by ring
    _ ≤ B * ∑ y ∈ S, siteOccMean (d := d) ψ y :=
        mul_le_mul_of_nonneg_left hrem_sq hB_nn

lemma abs_expect_rawBondTJ_le {J : ℝ} (hJ : 0 ≤ J) (u v : V d L) {ψ : Vec d L}
    (hψ : ψ ∈ projectedSpace (V d L)) :
    |expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ| ≤
      (2 + 7 * J) * (siteOccMean (d := d) ψ u + siteOccMean (d := d) ψ v) := by
  have hraw0 : ∀ φ : Vec d L, ∀ X : Occupation d L,
      noElectronOn (d := d) ({u, v} : SetOfSites d L) X →
        rawBondTJ (d := d) J u v φ X = 0 := by
    intro φ X hno
    have hu : (u, (0 : Fin 2)) ∉ X ∧ (u, (1 : Fin 2)) ∉ X := hno u (by simp)
    have huσ : ∀ σ : Fin 2, (u, σ) ∉ X := fun σ => by fin_cases σ <;> [exact hu.1; exact hu.2]
    have hhop0 : (-∑ σ : Fin 2, create (u, σ) * annihilate (v, σ)) φ X = 0 := by
      rw [LinearMap.neg_apply, PiLp.neg_apply, end_sum_apply, neg_eq_zero]
      exact Finset.sum_eq_zero fun σ _ => create_annihilate_of_notMem (huσ σ) φ
    have hsingle0 : ∀ χ : Vec d L, singleOp u χ X = 0 := by
      intro χ
      rw [singleOp_apply]
      unfold siteOcc
      rw [Fin.sum_univ_two]
      simp [hu.1, hu.2]
    have hspin0 : ∀ (a : Fin 3) (χ : Vec d L), spinOp a u χ X = 0 := by
      intro a χ
      unfold spinOp
      rw [end_sum_apply]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [end_sum_apply]
      refine Finset.sum_eq_zero fun τ _ => ?_
      rw [LinearMap.smul_apply, PiLp.smul_apply, create_annihilate_of_notMem (huσ σ), smul_zero]
    have hsing0 : singletOp u v φ X = 0 := by
      unfold singletOp
      rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
        PiLp.sub_apply, PiLp.smul_apply, hsingle0, smul_zero, zero_sub,
        end_sum_apply, neg_eq_zero]
      exact Finset.sum_eq_zero fun a _ => by rw [Module.End.mul_apply, hspin0]
    unfold rawBondTJ
    rw [LinearMap.sub_apply, LinearMap.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
      hhop0, hsing0, smul_zero, sub_zero]
  have h1 := abs_expect_compress_le_of_vanish (S := ({u, v} : SetOfSites d L))
    (by positivity : 0 ≤ 2 + 7 * J) (BlockLocal.rawBondTJ_mem (d := d) J u v)
    hraw0 (onorm_compress_rawBondTJ_le hJ u v) hψ
  have h2 : ∑ y ∈ ({u, v} : SetOfSites d L), siteOccMean (d := d) ψ y ≤
      siteOccMean (d := d) ψ u + siteOccMean (d := d) ψ v := by
    by_cases huv : u = v
    · subst huv
      simpa using siteOccMean_nonneg (d := d) ψ u
    · rw [Finset.sum_pair huv]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

def zEmptySlope (d : Dim) (J C₀ ε : ℝ) : ℝ :=
  4 * (d.toNat : ℝ) * (2 + 7 * J) + 2 * (shortFactor d C₀ + ε) * J

theorem abs_rawZ_sub_emptyDensity_le (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀)
    {h : ℕ} (hh : h ≤ torusSites d L) :
    |rawZ Z J L h - emptyDensity Z| ≤ zEmptySlope d J C₀ ε * (1 - holeDensity d L h) := by
  obtain ⟨ψ, hψ, h1, hF⟩ := exists_groundVector (Z.ham J L) _ (projected_nonzero d L h)
  change expect (Z.ham J L) ψ = Z.F J L h at hF
  have hN := torusSites_pos d L
  have hsum_occ := sum_siteOccMean_sectorP hh hψ h1
  have htJ : |expect (tJOp (torusGraph d.toNat L) J) ψ| ≤
      4 * (d.toNat : ℝ) * (2 + 7 * J) * ((torusSites d L - h : ℕ) : ℝ) := by
    let G := torusGraph d.toNat L
    have heq : expect (tJOp G J) ψ =
        ∑ u : V d L, ∑ v : V d L,
          if G.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ else 0 := by
      unfold expect
      rw [tJOp_eq_sum_rawBondTJ G J hψ.1, LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [LinearMap.sum_apply, inner_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> simp
    rw [heq]
    calc |∑ u : V d L, ∑ v : V d L,
            if G.Adj u v then expect (compress (d := d) (rawBondTJ (d := d) J u v)) ψ else 0|
        ≤ ∑ u : V d L, ∑ v : V d L,
            if G.Adj u v then
              (2 + 7 * J) * (siteOccMean (d := d) ψ u + siteOccMean (d := d) ψ v) else 0 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          by_cases hadj : G.Adj u v
          · rw [ite_eq_left hadj, ite_eq_left hadj]
            exact abs_expect_rawBondTJ_le hj.le u v hψ.1
          · simp [hadj]
      _ = (2 + 7 * J) * (2 * ∑ u : V d L,
            (∑ v : V d L, if G.Adj u v then (1 : ℝ) else 0) * siteOccMean (d := d) ψ u) := by
          have hs2 : (∑ u : V d L, ∑ v : V d L,
              if G.Adj u v then siteOccMean (d := d) ψ v else 0) =
              ∑ v : V d L, ∑ u : V d L, if G.Adj v u then siteOccMean (d := d) ψ v else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by
              simp [G.adj_comm]
          have hpull : ∀ u : V d L,
              (∑ v : V d L, if G.Adj u v then siteOccMean (d := d) ψ u else 0) =
                (∑ v : V d L, if G.Adj u v then (1 : ℝ) else 0) * siteOccMean (d := d) ψ u := by
            intro u; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_; split_ifs <;> ring
          calc _ = (2 + 7 * J) *
                ((∑ u : V d L, ∑ v : V d L, if G.Adj u v then siteOccMean (d := d) ψ u else 0) +
                 (∑ u : V d L, ∑ v : V d L, if G.Adj u v then siteOccMean (d := d) ψ v else 0)) := by
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [← Finset.sum_add_distrib, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                split_ifs <;> ring
            _ = _ := by rw [hs2]; simp_rw [hpull]; ring
      _ ≤ (2 + 7 * J) * (2 * ((2 * (d.toNat : ℝ)) * ∑ u : V d L, siteOccMean (d := d) ψ u)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            (by positivity)
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right ?_ (siteOccMean_nonneg ψ u)
          rw [Finset.sum_boole]
          have hdeg := torus_degLe d.toNat L u
          have hc' : ((Finset.univ.filter (G.Adj u)).card : ℝ) ≤ ((2 * d.toNat : ℕ) : ℝ) := by
            exact_mod_cast hdeg
          push_cast at hc'
          exact hc'
      _ = 4 * (d.toNat : ℝ) * (2 + 7 * J) * ((torusSites d L - h : ℕ) : ℝ) := by
          rw [hsum_occ]; ring
  have hZ : |expect (Z.total L) ψ - (torusSites d L : ℝ) * emptyDensity Z| ≤
      2 * (shortFactor d C₀ + ε) * J * ((torusSites d L - h : ℕ) : ℝ) := by
    unfold Perturbation.total
    rw [expect_sum_op, ← sum_termConst_re (L := L), ← Finset.sum_sub_distrib]
    calc |∑ S : SetOfSites d L, (expect (Z.term S) ψ - (termConst Z S).re)|
        ≤ ∑ S : SetOfSites d L, |expect (Z.term S) ψ - (termConst Z S).re * ‖ψ‖ ^ 2| := by
          rw [h1, one_pow]
          simpa only [mul_one] using Finset.abs_sum_le_sum_abs
            (fun S => expect (Z.term S) ψ - (termConst Z S).re) Finset.univ
      _ ≤ ∑ S : SetOfSites d L,
            2 * onorm (d := d) (Z.term S) * ∑ y ∈ S, siteOccMean (d := d) ψ y :=
          Finset.sum_le_sum fun S _ => abs_expect_term_sub_const_le S hψ.1
      _ = 2 * ∑ y : V d L, siteOccMean (d := d) ψ y *
            (∑ S : SetOfSites d L, if y ∈ S then onorm (d := d) (Z.term S) else 0) := by
          have hrew : ∀ S : SetOfSites d L,
              2 * onorm (d := d) (Z.term S) * (∑ y ∈ S, siteOccMean (d := d) ψ y) =
              ∑ y : V d L, 2 * siteOccMean (d := d) ψ y *
                (if y ∈ S then onorm (d := d) (Z.term S) else 0) := by
            intro S
            have hfilt : ∑ y ∈ S, siteOccMean (d := d) ψ y =
                ∑ y : V d L, if y ∈ S then siteOccMean (d := d) ψ y else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext; simp
            rw [hfilt, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
          simp_rw [hrew]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.mul_sum, mul_assoc]
      _ ≤ 2 * ∑ y : V d L, siteOccMean (d := d) ψ y * ((shortFactor d C₀ + ε) * J) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left (term_moment hA hL ht hj hc y) (siteOccMean_nonneg ψ y)
      _ = 2 * (shortFactor d C₀ + ε) * J * ((torusSites d L - h : ℕ) : ℝ) := by
          rw [← Finset.sum_mul, hsum_occ]; ring
  have hham : expect (Z.ham J L) ψ =
      expect (tJOp (torusGraph d.toNat L) J) ψ + expect (Z.total L) ψ := by
    unfold Perturbation.ham expect
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  have hnum : |Z.F J L h - (torusSites d L : ℝ) * emptyDensity Z| ≤
      zEmptySlope d J C₀ ε * ((torusSites d L - h : ℕ) : ℝ) := by
    rw [← hF, hham, show expect (tJOp (torusGraph d.toNat L) J) ψ + expect (Z.total L) ψ -
      (torusSites d L : ℝ) * emptyDensity Z =
      expect (tJOp (torusGraph d.toNat L) J) ψ +
        (expect (Z.total L) ψ - (torusSites d L : ℝ) * emptyDensity Z) by ring]
    refine (abs_add_le _ _).trans ((add_le_add htJ hZ).trans (le_of_eq ?_))
    unfold zEmptySlope
    ring
  rw [rawZ_eq, show Z.F J L h / (torusSites d L : ℝ) - emptyDensity Z =
    (Z.F J L h - (torusSites d L : ℝ) * emptyDensity Z) / (torusSites d L : ℝ) by
      field_simp [hN.ne'],
    abs_div, abs_of_pos hN, div_le_iff₀ hN]
  have hsub_eq : (1 - holeDensity d L h) * (torusSites d L : ℝ) =
      ((torusSites d L - h : ℕ) : ℝ) := by
    unfold holeDensity
    rw [Nat.cast_sub hh]
    field_simp [hN.ne']
  calc |Z.F J L h - (torusSites d L : ℝ) * emptyDensity Z|
      ≤ zEmptySlope d J C₀ ε * ((torusSites d L - h : ℕ) : ℝ) := hnum
    _ = zEmptySlope d J C₀ ε * (1 - holeDensity d L h) * (torusSites d L : ℝ) := by
        rw [← hsub_eq]; ring

end EmptyEndpoint

end FixedU
