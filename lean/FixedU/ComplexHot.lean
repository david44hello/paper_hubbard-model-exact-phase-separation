-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- The Hot estimates for complex amplitudes.
module

public import FixedU.ComplexCounts
public import WeakExchange.AbsorbHot
import all WeakExchange.AbsorbHot
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder


namespace Absorb.ZCase
section TwoHoleOccupation

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma ordCost_nn (x y : Sites d L) (f : CWave d L) :
    0 ≤ ordCost (stdSign _) x y f :=
  Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _
lemma fiveEnergy_nonneg (R : ℝ) (q : ℕ) (f : CWave d L) (a : Sites d L) :
    0 ≤ fiveEnergy d R q f a :=
  mul_nonneg (sq_nonneg R) (Finset.sum_nonneg fun e _ => ordCost_nn e.1 e.2 f)

/-- Rescaled `3Q` two-hole bound at the start of Section 6:
`⟨n_{3Q}⟩_f ≤ ε' * 𝒦_Q + C_{ε'} * s₁^d * ‖f‖²`. -/
theorem occupation_enlarged_eps (d : Dim) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C_eps R_eps : ℝ, 0 < C_eps ∧ 1 ≤ R_eps ∧
      ∀ {L q : ℕ} [NeZero L], 3 ≤ L → ∀ (_ : Grid d L q),
      ∀ {R : ℝ}, R_eps ≤ R → 1 ≤ (q : ℝ) / R →
      ∀ {a : Sites d L}, a ∈ corners d L q → ∀ (f : CWave d L),
        occupation d (enlarged d L q a) f ≤
          ε' * fiveEnergy d R q f a +
            C_eps * ((q : ℝ) / R) ^ d.toNat * nsq f := by
  have hε_sub : 0 < ε' / (3 : ℝ) ^ d.toNat := div_pos hε' (by positivity)
  obtain ⟨C₀, R₀, hC₀, hR₀, hcube⟩ := FixedU.complex_cube_occupation d hε_sub
  refine ⟨(3 : ℝ) ^ d.toNat * C₀, R₀, by positivity, hR₀, ?_⟩
  intro L q _ hL3 D R hR hs₁ a ha f
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) D.divides
  rw [enlarged_eq_nearCube_one D.positive D.divides ha]
  have hbiU_occ : occupation d (nearCube d L q 1 a) f ≤
      ∑ b ∈ neighborhood d q 1 a, occupation d (cube q b) f := by
    unfold occupation nearCube
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hset : holes η ∩ (neighborhood d q 1 a).biUnion (cube q) =
        (neighborhood d q 1 a).biUnion (fun b => holes η ∩ cube q b) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      exact ⟨fun ⟨h1, b, hb, h2⟩ => ⟨b, hb, h1, h2⟩,
        fun ⟨b, hb, h1, h2⟩ => ⟨h1, b, hb, h2⟩⟩
    rw [hset]
    exact_mod_cast Finset.card_biUnion_le
  have hsub_five : ∀ b ∈ neighborhood d q 1 a, cube q b ⊆ fiveCube d L q a := by
    intro b hb
    exact (Finset.subset_biUnion_of_mem (cube q) hb).trans (nearCube_mono (by decide : 1 ≤ 2) a)
  have hkin_mono : ∀ b ∈ neighborhood d q 1 a,
      R ^ 2 * kinetic d (cube q b) f ≤ fiveEnergy d R q f a := by
    intro b hb
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun e _ _ => ordCost_nn e.1 e.2 f)
    intro e he
    obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hs := hsub_five b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs h1, hs h2⟩, hadj⟩
  have heach : ∀ b ∈ neighborhood d q 1 a,
      occupation d (cube q b) f ≤
        (ε' / (3 : ℝ) ^ d.toNat) * fiveEnergy d R q f a +
          C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f := by
    intro b hb
    refine (hcube hL3 hqL hR hs₁ b f).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (hkin_mono b hb) hε_sub.le) le_rfl
  have hcard : ((neighborhood d q 1 a).card : ℝ) ≤ (3 : ℝ) ^ d.toNat := by
    have hn := neighborhood_card (d := d) (L := L) (q := q) (r := 1) a
    exact_mod_cast hn
  calc
    occupation d (nearCube d L q 1 a) f
      ≤ ∑ b ∈ neighborhood d q 1 a, occupation d (cube q b) f := hbiU_occ
    _ ≤ ∑ _b ∈ neighborhood d q 1 a,
          ((ε' / (3 : ℝ) ^ d.toNat) * fiveEnergy d R q f a +
            C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f) := Finset.sum_le_sum heach
    _ = ((neighborhood d q 1 a).card : ℝ) *
          ((ε' / (3 : ℝ) ^ d.toNat) * fiveEnergy d R q f a +
            C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 : ℝ) ^ d.toNat *
          ((ε' / (3 : ℝ) ^ d.toNat) * fiveEnergy d R q f a +
            C₀ * ((q : ℝ) / R) ^ d.toNat * nsq f) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        have := fiveEnergy_nonneg R q f a
        have := nsq_nonneg f
        positivity
    _ = ε' * fiveEnergy d R q f a +
          ((3 : ℝ) ^ d.toNat * C₀) * ((q : ℝ) / R) ^ d.toNat * nsq f := by
        field_simp

/-- Because `supp(D.χ a) ⊆ 3a = enlarged d L q a` and `|D.χ a| ≤ 1`, the expected smoothed
count is bounded by `occupation d (enlarged d L q a) f`. -/
lemma mean_blockCount_le_occupation_enlarged {q : ℕ} (D : Grid d L q)
    {a : Sites d L} (ha : a ∈ corners d L q) (f : CWave d L) :
    ∑ ξ, ‖f ξ‖ ^ 2 * blockCount (D.χ a) (holes ξ) ≤
      occupation d (enlarged d L q a) f := by
  unfold occupation
  refine Finset.sum_le_sum fun ξ _ => ?_
  rw [mul_comm (‖f ξ‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hsupp : ∀ x ∈ holes ξ, D.χ a x ≠ 0 → x ∈ enlarged d L q a := by
    intro x _ hne
    obtain ⟨y, hy, hdist⟩ := D.support a ha x hne
    let b := Whitney.cornerOf q x
    have hbc : b ∈ corners d L q := Whitney.cornerOf_mem_corners x
    have hxb : x ∈ cube q b := Whitney.mem_cube_cornerOf D.positive x
    have hba : torusMaxDist b a ≤ 1 * q :=
      torusMaxDist_corners_le_of_mem_cube D.positive D.divides hbc ha hxb hy (by omega)
    rw [enlarged_eq_nearCube_one D.positive D.divides ha]
    exact Finset.mem_biUnion.mpr ⟨b,
      (mem_neighborhood_iff D.positive D.divides ha hbc).mpr hba, hxb⟩
  calc
    blockCount (D.χ a) (holes ξ)
      = ∑ x ∈ holes ξ, D.χ a x ^ 2 := rfl
    _ = ∑ x ∈ holes ξ ∩ enlarged d L q a, D.χ a x ^ 2 := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_
        have h0 : D.χ a x = 0 := by_contra fun hne =>
          hnot (Finset.mem_inter.mpr ⟨hx, hsupp x hx hne⟩)
        simp [h0]
    _ ≤ ∑ _x ∈ holes ξ ∩ enlarged d L q a, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hr := D.range a ha x
        nlinarith [hr.1, hr.2]
    _ = ((holes ξ ∩ enlarged d L q a).card : ℝ) := by simp

end TwoHoleOccupation
section HotCubes

private lemma abs_clip_sub_le (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_le_abs (a - b)
  simp only [max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Sitewise vacancy weight `⟨n_x⟩_f`. -/
def siteOccupation {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (f : TJConf V → ℂ) : ℝ :=
  ∑ η, if η x = none then ‖f η‖ ^ 2 else 0

lemma siteOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (f : TJConf V → ℂ) : 0 ≤ siteOccupation x f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma sum_siteOccupation_eq (Y : Region d L) (f : CWave d L) :
    ∑ x ∈ Y, siteOccupation x f = occupation d Y f := by
  unfold siteOccupation occupation
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hset : Y.filter (fun x => η x = none) = holes η ∩ Y := by
    ext x; simp [Finset.mem_inter, and_comm]
  rw [hset]

/-- Weighted hole occupation `⟨φ f, φ f⟩ = ∑_x φ(x)² ⟨n_x⟩_f`. -/
def weightedOccupation {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (f : TJConf V → ℂ) : ℝ :=
  ∑ x, φ x ^ 2 * siteOccupation x f

lemma weightedOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (f : TJConf V → ℂ) : 0 ≤ weightedOccupation φ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)

/-- Ordered bond hopping cost for the one-hole amplitude multiplied by `φ`. -/
def weightedOrdCost {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (φ : V → ℝ) (x y : V) (f : TJConf V → ℂ) : ℝ :=
  ∑ η, if η x = none then
      (if η y = none then φ x ^ 2 * ‖f η‖ ^ 2
       else (1 / 2) * ‖φ y • f (swapAt x y η) - (φ x * holeSign s x y η) • f η‖ ^ 2)
    else 0

lemma weightedOrdCost_nonneg {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (φ : V → ℝ) (x y : V) (f : TJConf V → ℂ) :
    0 ≤ weightedOrdCost s φ x y f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Rescaled weighted kinetic energy `𝒦[φ f]` of Section 4.4 and Section 6. -/
def weightedKinetic (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (φ : Sites d L → ℝ)
    (f : CWave d L) : ℝ :=
  R ^ 2 * ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) φ e.1 e.2 f

/-- Hot cubes `𝒴 = {Q ∈ corners : dist(Q) ≤ M ∧ 𝒦_Q ≥ C₂ s₁^d ‖f‖²}`. -/
def hotCubes (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : CWave d L) : Finset (Sites d L) :=
  (corners d L q).filter fun a =>
    withinDist d L q u M a ∧ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f ≤ fiveEnergy d R q f a

/-- Radius-truncated hot cubes `𝒴_r = {Q ∈ 𝒴 : dist(Q) ≤ r - 8}`. -/
def hotCubesAt (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : CWave d L) (r : ℕ) : Finset (Sites d L) :=
  (hotCubes d L q M R C₂ u f).filter fun a => withinDist d L q u (r - 8) a

/-- Enlarged hot zone `𝒴_r^+`, the `5`-step cube neighborhood of `𝒴_r` (so that every cube
outside `𝒴_r^+` has its entire `5Q` neighborhood disjoint from `supp(ψ̃_r)`). -/
def hotZone (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : CWave d L) (r : ℕ) : Finset (Sites d L) :=
  (hotCubesAt d L q M R C₂ u f r).biUnion (neighborhood d q 5)

/-- Core site region `⋃_{Q ∈ 𝒴_r} 5Q` on which `ψ̃_r = 1`. -/
def hotCore (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : CWave d L) (r : ℕ) : Region d L :=
  (hotCubesAt d L q M R C₂ u f r).biUnion (fiveCube d L q)

/-- Any site where `psiTildeHot ≠ 0` (or `psiHot ≠ 1`) belongs to a cube within `3` steps
of `𝒴_r` (and hence in `hotZone`). -/
lemma cornerOf_mem_neighborhood_three_of_hotAngle_ne_zero (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : CWave d L} {x : Sites d L}
    (hne : hotAngle q (hotCore d L q M R C₂ u f r) x ≠ 0) :
    ∃ Q ∈ hotCubesAt d L q M R C₂ u f r,
      Whitney.cornerOf q x ∈ neighborhood d q 3 Q := by
  set U := hotCore d L q M R C₂ u f r
  have hUne : U.Nonempty := by
    by_contra hempty
    exact hne (hotAngle_eq_zero_of_far hq (Or.inl (Finset.not_nonempty_iff_eq_empty.mp hempty)))
  have hdist_lt : 2 * Whitney.torusDist U x < q := by
    by_contra hge
    exact hne (hotAngle_eq_zero_of_far hq (Or.inr (le_of_not_gt hge)))
  obtain ⟨z, hzU, hdz⟩ := Whitney.exists_mem_torusDist hUne x
  obtain ⟨Q, hQ, hz5⟩ := Finset.mem_biUnion.mp hzU
  obtain ⟨b, hb2, hzb⟩ := Finset.mem_biUnion.mp hz5
  have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hbc : b ∈ corners d L q := neighborhood_subset_corners hL hQc hb2
  have hxc : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
  have hxb_dist : torusMaxDist (Whitney.cornerOf q x) b ≤ 1 * q :=
    torusMaxDist_corners_le_of_mem_cube hq hL hxc hbc
      (Whitney.mem_cube_cornerOf hq x) hzb (by omega)
  have hbQ_dist : torusMaxDist b Q ≤ 2 * q :=
    (mem_neighborhood_iff hq hL hQc hbc).mp hb2
  refine ⟨Q, hQ, (mem_neighborhood_iff hq hL hQc hxc).mpr ?_⟩
  calc
    torusMaxDist (Whitney.cornerOf q x) Q
      ≤ torusMaxDist (Whitney.cornerOf q x) b + torusMaxDist b Q :=
        Whitney.torusMaxDist_triangle _ b Q
    _ ≤ 1 * q + 2 * q := Nat.add_le_add hxb_dist hbQ_dist
    _ = 3 * q := by ring

lemma psiHot_eq_one_outside_three (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : CWave d L} {x : Sites d L}
    (hout : ∀ Q ∈ hotCubesAt d L q M R C₂ u f r,
      Whitney.cornerOf q x ∉ neighborhood d q 3 Q) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 ∧
      psiTildeHot q (hotCore d L q M R C₂ u f r) x = 0 := by
  have h0 : hotAngle q (hotCore d L q M R C₂ u f r) x = 0 := by
    by_contra hne
    obtain ⟨Q, hQ, hmem⟩ :=
      cornerOf_mem_neighborhood_three_of_hotAngle_ne_zero hq hL hne
    exact hout Q hQ hmem
  simp [psiHot, psiTildeHot, h0]

/-- On all cubes `a` with `¬ withinDist (r - 5) a` (in particular all cubes with `dist ≥ r - 4`,
including all cubes within `5` steps of `𝒪_r`), `psiHot = 1` and `psiTildeHot = 0`. -/
lemma psiHot_eq_one_of_not_withinDist (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} (hr : 8 ≤ r) {R C₂ : ℝ} {u : Sites d L → Kind} {f : CWave d L}
    {a x : Sites d L} (ha : a ∈ corners d L q)
    (hnot : ¬ withinDist d L q u (r - 5) a) (hx : x ∈ cube q a) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 ∧
      psiTildeHot q (hotCore d L q M R C₂ u f r) x = 0 := by
  apply psiHot_eq_one_outside_three hq hL
  intro Q hQ hmem
  have heq := Whitney.eq_cornerOf_of_mem_cube hL ha hx
  rw [← heq] at hmem
  have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hQ_dist : withinDist d L q u (r - 8) Q := (Finset.mem_filter.mp hQ).2
  have haQ : torusMaxDist Q a ≤ 3 * q := by
    rw [Whitney.torusMaxDist_comm]
    exact (mem_neighborhood_iff hq hL hQc ha).mp hmem
  have ha_in := withinDist_step haQ hQ_dist
  rw [show r - 8 + 3 = r - 5 by omega] at ha_in
  exact hnot ha_in

/-- For every cube `a ∉ hotZone` (`𝒴_r^+`), `psiHot = 1` and `psiTildeHot = 0` throughout
`fiveCube d L q a` (`5a`). -/
lemma psiHot_eq_one_on_fiveCube_of_not_mem_hotZone (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : CWave d L}
    {a x : Sites d L} (ha : a ∈ corners d L q)
    (hnot : a ∉ hotZone d L q M R C₂ u f r) (hx : x ∈ fiveCube d L q a) :
    psiHot q (hotCore d L q M R C₂ u f r) x = 1 ∧
      psiTildeHot q (hotCore d L q M R C₂ u f r) x = 0 := by
  apply psiHot_eq_one_outside_three hq hL
  intro Q hQ hmem
  obtain ⟨b, hb2, hxb⟩ := Finset.mem_biUnion.mp hx
  have hbc : b ∈ corners d L q := neighborhood_subset_corners hL ha hb2
  have hbeq := Whitney.eq_cornerOf_of_mem_cube hL hbc hxb
  rw [← hbeq] at hmem
  have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hba : torusMaxDist a b ≤ 2 * q := by
    rw [Whitney.torusMaxDist_comm]
    exact (mem_neighborhood_iff hq hL ha hbc).mp hb2
  have hbQ : torusMaxDist b Q ≤ 3 * q :=
    (mem_neighborhood_iff hq hL hQc hbc).mp hmem
  have haQ : torusMaxDist a Q ≤ 5 * q := by
    calc torusMaxDist a Q ≤ torusMaxDist a b + torusMaxDist b Q :=
          Whitney.torusMaxDist_triangle a b Q
      _ ≤ 2 * q + 3 * q := Nat.add_le_add hba hbQ
      _ = 5 * q := by ring
  exact hnot (Finset.mem_biUnion.mpr ⟨Q, hQ, (mem_neighborhood_iff hq hL hQc ha).mpr haQ⟩)

/-- Lower bound `∑_{Q ∈ 𝒴_r} 𝒦_Q ≤ 5^d · 𝒦[ψ̃_r f]`. -/
lemma sum_hotCubesAt_le_weightedKinetic (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : CWave d L} :
    ∑ Q ∈ hotCubesAt d L q M R C₂ u f r, fiveEnergy d R q f Q ≤
      (5 : ℝ) ^ d.toNat *
        weightedKinetic d R (psiTildeHot q (hotCore d L q M R C₂ u f r)) f := by
  set Yr := hotCubesAt d L q M R C₂ u f r
  set Ur := hotCore d L q M R C₂ u f r
  set ψt := psiTildeHot q Ur
  have hUr_le : R ^ 2 * kinetic d Ur f ≤ weightedKinetic d R ψt f := by
    unfold weightedKinetic kinetic
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
    have hsub : bonds d L Ur ⊆ bonds d L Finset.univ := by
      intro e he
      obtain ⟨_, hadj⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hadj⟩
    have heq_on : ∀ e ∈ bonds d L Ur,
        ordCost (stdSign _) e.1 e.2 f = weightedOrdCost (stdSign _) ψt e.1 e.2 f := by
      intro e he
      obtain ⟨hp, _⟩ := Finset.mem_filter.mp he
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have hψ1 : ψt e.1 = 1 := psiTildeHot_eq_one_of_mem h1
      have hψ2 : ψt e.2 = 1 := psiTildeHot_eq_one_of_mem h2
      unfold ordCost weightedOrdCost
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [hψ1, hψ2]
      split_ifs <;> simp
    calc
      ∑ e ∈ bonds d L Ur, ordCost (stdSign _) e.1 e.2 f
        = ∑ e ∈ bonds d L Ur, weightedOrdCost (stdSign _) ψt e.1 e.2 f :=
          Finset.sum_congr rfl heq_on
      _ ≤ ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) ψt e.1 e.2 f :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => weightedOrdCost_nonneg _ _ _ _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hUr_le (by positivity))
  unfold fiveEnergy kinetic
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((5 : ℝ) ^ d.toNat) (R ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
  have hQ_sub : ∀ Q ∈ Yr, bonds d L (fiveCube d L q Q) ⊆ bonds d L Ur := by
    intro Q hQ e he
    obtain ⟨hp, hadj⟩ := Finset.mem_filter.mp he
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hs : fiveCube d L q Q ⊆ Ur := Finset.subset_biUnion_of_mem (fiveCube d L q) hQ
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs h1, hs h2⟩, hadj⟩
  calc
    ∑ Q ∈ Yr, ∑ e ∈ bonds d L (fiveCube d L q Q), ordCost (stdSign _) e.1 e.2 f
      = ∑ Q ∈ Yr, ∑ e ∈ bonds d L Ur,
          if e ∈ bonds d L (fiveCube d L q Q) then ordCost (stdSign _) e.1 e.2 f else 0 := by
        refine Finset.sum_congr rfl fun Q hQ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (hQ_sub Q hQ)]
    _ = ∑ e ∈ bonds d L Ur,
          ((Yr.filter fun Q => e ∈ bonds d L (fiveCube d L q Q)).card : ℝ) *
            ordCost (stdSign _) e.1 e.2 f := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ bonds d L Ur, (5 : ℝ) ^ d.toNat * ordCost (stdSign _) e.1 e.2 f := by
        refine Finset.sum_le_sum fun e _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (ordCost_nn e.1 e.2 f)
        let c1 := Whitney.cornerOf q e.1
        have hc1 : c1 ∈ corners d L q := Whitney.cornerOf_mem_corners e.1
        have hsub_n : (Yr.filter fun Q => e ∈ bonds d L (fiveCube d L q Q)) ⊆
            neighborhood d q 2 c1 := by
          intro Q hQf
          obtain ⟨hQYr, he5⟩ := Finset.mem_filter.mp hQf
          have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQYr).1).1
          have he1_5 : e.1 ∈ fiveCube d L q Q := (Finset.mem_product.mp (Finset.mem_filter.mp he5).1).1
          obtain ⟨b, hb2, he1_b⟩ := Finset.mem_biUnion.mp he1_5
          have hbc : b ∈ corners d L q := neighborhood_subset_corners hL hQc hb2
          have hbc1 : b = c1 := Whitney.eq_cornerOf_of_mem_cube hL hbc he1_b
          rw [hbc1] at hb2
          exact (mem_neighborhood_comm hq hL hQc hc1).mp hb2
        have hcard : (Yr.filter fun Q => e ∈ bonds d L (fiveCube d L q Q)).card ≤ 5 ^ d.toNat :=
          (Finset.card_le_card hsub_n).trans
            (by simpa using neighborhood_card (d := d) (L := L) (q := q) (r := 2) c1)
        exact_mod_cast hcard
    _ = (5 : ℝ) ^ d.toNat * ∑ e ∈ bonds d L Ur, ordCost (stdSign _) e.1 e.2 f := by
        rw [← Finset.mul_sum]

/-- Three-case enlarged-occupation bound over all `a ∈ hotZone` (`𝒴_r^+`), the common engine
for Equation (6.2) and for Step 2's hot-zone payment bound. -/
lemma sum_hotZone_occupation_enlarged_le {ε' C_eps : ℝ} (hε' : 0 ≤ ε')
    (D : Grid d L q)
    {J b R C₂ : ℝ} (_hJ : 0 < J) (hb : b ≤ 1) (hC₂ : 0 < C₂)
    (hR_eq : R = polaronR d (4 / J)) (hR : 0 < R)
    {M r : ℕ} (hr : 10 ≤ r) (hrM : r + 10 ≤ M)
    {u : Sites d L → Kind} {f : CWave d L} (hf : D.complexAllowed J b M u f)
    (htwo : ∀ a ∈ corners d L q,
      occupation d (enlarged d L q a) f ≤
        ε' * fiveEnergy d R q f a + C_eps * ((q : ℝ) / R) ^ d.toNat * nsq f) :
    let Yr := hotCubesAt d L q M R C₂ u f r
    let Yz := hotZone d L q M R C₂ u f r
    ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
      (ε' + (11 : ℝ) ^ d.toNat *
        (ε' + (max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)) / C₂)) *
        ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
  intro Yr Yz
  set s₁ := (q : ℝ) / R
  have hs₁_pos : 0 < s₁ := by
    have := D.positive
    dsimp only [s₁]
    positivity
  set C_vol := max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)
  have hρ_pos := Sec1.rhoStarConst_pos d
  have hC_vol_nn : 0 ≤ C_vol := le_trans (by positivity) (le_max_right _ _)
  have hwidth_eq : width d J q = s₁ := by unfold width; rw [← hR_eq]
  have hYz_corners : Yz ⊆ corners d L q := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    exact neighborhood_subset_corners D.divides
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 haQ
  have hYz_dist : ∀ a ∈ Yz, withinDist d L q u (r - 3) a := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
    have hac : a ∈ corners d L q := hYz_corners ha
    have hQd : withinDist d L q u (r - 8) Q := (Finset.mem_filter.mp hQ).2
    have hdist : torusMaxDist Q a ≤ 5 * q := by
      rw [Whitney.torusMaxDist_comm]
      exact (mem_neighborhood_iff D.positive D.divides hQc hac).mp haQ
    have hstep := withinDist_step hdist hQd
    rwa [show r - 8 + 5 = r - 3 by omega] at hstep
  have hper_a : ∀ a ∈ Yz,
      occupation d (enlarged d L q a) f ≤
        (if a ∈ Yr then ε' * fiveEnergy d R q f a else 0) +
          (ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f := by
    intro a haYz
    have hac : a ∈ corners d L q := hYz_corners haYz
    have haM : withinDist d L q u M a :=
      withinDist_mono (by omega : r - 3 ≤ M) (hYz_dist a haYz)
    by_cases haYr : a ∈ Yr
    · rw [ite_eq_left haYr]
      have ht := htwo a hac
      have h1 : C_eps ≤ C_vol := le_max_left _ _
      have h2 : 0 ≤ ε' * C₂ := mul_nonneg hε' hC₂.le
      have h3 : 0 ≤ s₁ ^ d.toNat * nsq f := mul_nonneg (by positivity) (nsq_nonneg f)
      nlinarith
    · rw [ite_eq_right haYr, zero_add]
      by_cases haY : a ∈ hotCubes d L q M R C₂ u f
      · have hnot8 : ¬ withinDist d L q u (r - 8) a :=
          fun h8 => haYr (Finset.mem_filter.mpr ⟨haY, h8⟩)
        have hfull_nb : ∀ b ∈ neighborhood d q 1 a, u b = .full := by
          intro b hb
          have hbc : b ∈ corners d L q := neighborhood_subset_corners D.divides hac hb
          have hba : torusMaxDist b a ≤ 1 * q :=
            (mem_neighborhood_iff D.positive D.divides hac hbc).mp hb
          have hb_in : withinDist d L q u ((r - 3) + 1) b :=
            withinDist_step (by rwa [Whitney.torusMaxDist_comm]) (hYz_dist a haYz)
          have hb_M : withinDist d L q u M b :=
            withinDist_mono (by omega : (r - 3) + 1 ≤ M) hb_in
          have hb_rich : (u b).rich := by
            by_contra hnr
            have h0 : withinDist d L q u 0 b := (withinDist_zero_iff hbc).mpr hnr
            have ha1 : withinDist d L q u 1 a := by simpa using withinDist_step hba h0
            exact hnot8 (withinDist_mono (by omega : 1 ≤ r - 8) ha1)
          exact full_of_withinDist D hf hbc hb_M hb_rich
        have hocc_full : ∀ b ∈ neighborhood d q 1 a,
            occupation d (cube q b) f ≤
              (3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f := by
          intro b hb
          have hbc : b ∈ corners d L q := neighborhood_subset_corners D.divides hac hb
          have hub : u b = .full := hfull_nb b hb
          unfold occupation nsq
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun ξ _ => ?_
          by_cases h0 : f ξ = 0
          · simp [h0]
          · have hfit := hf.1 ξ h0 b hbc
            rw [hub] at hfit
            have hu_hi : D.occ J b (holes ξ) ≤ 3 := hfit.2.trans (by linarith)
            have hm₀ : 0 < rhoStarConst d * s₁ ^ d.toNat := by positivity
            have hbc_hi : blockCount (D.χ b) (holes ξ) ≤ 3 * (rhoStarConst d * s₁ ^ d.toNat) := by
              unfold Grid.occ at hu_hi
              rw [hwidth_eq] at hu_hi
              exact (div_le_iff₀ hm₀).mp hu_hi
            have hcard_le : ((holes ξ ∩ cube q b).card : ℝ) ≤
                (2 : ℝ) ^ d.toNat * blockCount (D.χ b) (holes ξ) := by
              have h1 : ((holes ξ ∩ cube q b).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat) ≤
                  blockCount (D.χ b) (holes ξ) := by
                calc
                  ((holes ξ ∩ cube q b).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)
                    = ∑ _x ∈ holes ξ ∩ cube q b, (1 / (2 : ℝ) ^ d.toNat) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ ∑ x ∈ holes ξ ∩ cube q b, D.χ b x ^ 2 :=
                      Finset.sum_le_sum fun x hx => D.onCube b hbc x (Finset.mem_inter.mp hx).2
                  _ ≤ blockCount (D.χ b) (holes ξ) :=
                      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
                        fun _ _ _ => sq_nonneg _
              have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ d.toNat)
              linarith [show (2 : ℝ) ^ d.toNat *
                (((holes ξ ∩ cube q b).card : ℝ) * (1 / (2 : ℝ) ^ d.toNat)) =
                ((holes ξ ∩ cube q b).card : ℝ) by field_simp]
            have hcomb : ((holes ξ ∩ cube q b).card : ℝ) ≤
                (3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat := by
              nlinarith [show (0 : ℝ) < (2 : ℝ) ^ d.toNat by positivity]
            exact mul_le_mul_of_nonneg_right hcomb (sq_nonneg _)
        rw [enlarged_eq_nearCube_one D.positive D.divides hac]
        have hbiU_occ : occupation d (nearCube d L q 1 a) f ≤
            ∑ b ∈ neighborhood d q 1 a, occupation d (cube q b) f := by
          unfold occupation nearCube
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun η _ => ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hset : holes η ∩ (neighborhood d q 1 a).biUnion (cube q) =
              (neighborhood d q 1 a).biUnion (fun b => holes η ∩ cube q b) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_biUnion]
            exact ⟨fun ⟨h1, b, hb, h2⟩ => ⟨b, hb, h1, h2⟩,
              fun ⟨b, hb, h1, h2⟩ => ⟨h1, b, hb, h2⟩⟩
          rw [hset]
          exact_mod_cast Finset.card_biUnion_le
        have hcard : ((neighborhood d q 1 a).card : ℝ) ≤ (3 : ℝ) ^ d.toNat := by
          have hn := neighborhood_card (d := d) (L := L) (q := q) (r := 1) a
          exact_mod_cast hn
        have hsum_nb : occupation d (nearCube d L q 1 a) f ≤
            (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f := by
          calc
            occupation d (nearCube d L q 1 a) f
              ≤ ∑ _b ∈ neighborhood d q 1 a,
                  ((3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f) :=
                hbiU_occ.trans (Finset.sum_le_sum hocc_full)
            _ = ((neighborhood d q 1 a).card : ℝ) *
                  ((3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (3 : ℝ) ^ d.toNat *
                  ((3 * (2 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f) :=
                mul_le_mul_of_nonneg_right hcard (by have := nsq_nonneg f; positivity)
            _ = (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d) * s₁ ^ d.toNat * nsq f := by
                rw [show (6 : ℝ) ^ d.toNat = (3 : ℝ) ^ d.toNat * (2 : ℝ) ^ d.toNat by
                  rw [← mul_pow]; norm_num]
                ring
        have hle_vol : 3 * (6 : ℝ) ^ d.toNat * rhoStarConst d ≤ ε' * C₂ + C_vol :=
          (le_max_right _ _).trans (le_add_of_nonneg_left (mul_nonneg hε' hC₂.le))
        exact hsum_nb.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle_vol (by positivity)) (nsq_nonneg f))
      · have hlt_K : fiveEnergy d R q f a < C₂ * s₁ ^ d.toNat * nsq f := by
          by_contra hge
          exact haY (Finset.mem_filter.mpr ⟨hac, haM, le_of_not_gt hge⟩)
        have ht := htwo a hac
        have h1 : C_eps ≤ C_vol := le_max_left _ _
        have h2 : ε' * fiveEnergy d R q f a ≤ ε' * (C₂ * s₁ ^ d.toNat * nsq f) :=
          mul_le_mul_of_nonneg_left hlt_K.le hε'
        have h3 : 0 ≤ s₁ ^ d.toNat * nsq f := mul_nonneg (by positivity) (nsq_nonneg f)
        nlinarith
  have hYr_sub : Yr ⊆ Yz := fun Q hQ =>
    Finset.mem_biUnion.mpr ⟨Q, hQ, mem_neighborhood_self q 5 Q⟩
  have hYz_card : (Yz.card : ℝ) ≤ (11 : ℝ) ^ d.toNat * (Yr.card : ℝ) := by
    have hnat : Yz.card ≤ Yr.card * 11 ^ d.toNat := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using Finset.sum_le_sum (s := Yr) fun Q _ =>
        neighborhood_card (d := d) (L := L) (q := q) (r := 5) Q
    have hc : (Yz.card : ℝ) ≤ (Yr.card : ℝ) * (11 : ℝ) ^ d.toNat := by exact_mod_cast hnat
    linarith
  have hYr_sum : (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) ≤
      (1 / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
    have h1 : ∑ _Q ∈ Yr, (C₂ * s₁ ^ d.toNat * nsq f) ≤ ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
      Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / C₂ by positivity)
    linarith [show (1 / C₂) * ((Yr.card : ℝ) * (C₂ * s₁ ^ d.toNat * nsq f)) =
      (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) by field_simp [hC₂.ne']]
  calc
    ∑ a ∈ Yz, occupation d (enlarged d L q a) f
      ≤ (∑ a ∈ Yz, if a ∈ Yr then ε' * fiveEnergy d R q f a else 0) +
          ∑ _a ∈ Yz, ((ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum hper_a
    _ = ε' * (∑ Q ∈ Yr, fiveEnergy d R q f Q) +
          (Yz.card : ℝ) * ((ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr hYr_sub, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ε' * (∑ Q ∈ Yr, fiveEnergy d R q f Q) +
          ((11 : ℝ) ^ d.toNat * (ε' * C₂ + C_vol)) *
            ((Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f)) := by
        have hm := mul_le_mul_of_nonneg_right hYz_card
          (show 0 ≤ (ε' * C₂ + C_vol) * s₁ ^ d.toNat * nsq f by
            have := nsq_nonneg f; positivity)
        linarith
    _ ≤ ε' * (∑ Q ∈ Yr, fiveEnergy d R q f Q) +
          ((11 : ℝ) ^ d.toNat * (ε' * C₂ + C_vol)) *
            ((1 / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hYr_sum (by positivity))
    _ = (ε' + (11 : ℝ) ^ d.toNat * (ε' + C_vol / C₂)) *
          ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
        field_simp [hC₂.ne']

/-- **Equation (6.2) (`\eqref{eq:hot}`) and Step 2 hot-zone `cubeWeight` bound**:
for any slope bound `M_slope ≥ 0` and cutoff penalty `C_cut ≥ 0`, there exist `C₂ ≥ 1`,
`R_hot ≥ 1`, and `C_hz > 0` (depending only on `d, M_slope, C_cut`) such that Equation (6.2)
holds with gain coefficient `1 / (2 · 5^d)` and `cubeWeight` on `𝒴_r^+` is bounded by
`C_hz · s₁⁻ᵈ · ∑_{Q ∈ 𝒴_r} 𝒦_Q`. -/
theorem hot_kinetic_excess (d : Dim) {M_slope C_cut C₂_min : ℝ}
    (hMs : 0 ≤ M_slope) (hCc : 0 ≤ C_cut) (hCmin : 1 ≤ C₂_min) :
    ∃ C₂ R_hot C_hz : ℝ, C₂_min ≤ C₂ ∧ 1 ≤ R_hot ∧ 0 < C_hz ∧
      ∀ {L q M r : ℕ} [NeZero L], 3 ≤ L → 10 ≤ r → r + 10 ≤ M →
      ∀ (D : Grid d L q) {J b m_res : ℝ},
      0 < J → b ≤ 1 → m_res ≤ M_slope →
      R_hot ≤ polaronR d (4 / J) → 1 ≤ width d J q →
      ∀ {u : Sites d L → Kind} {f : CWave d L}, D.complexAllowed J b M u f →
      ∀ {S_ψ : Finset (Sites d L)},
      S_ψ ⊆ hotZone d L q M (polaronR d (4 / J)) C₂ u f r →
        let R := polaronR d (4 / J)
        let Yr := hotCubesAt d L q M R C₂ u f r
        let Ur := hotCore d L q M R C₂ u f r
        ((1 / (2 * (5 : ℝ) ^ d.toNat)) * ∑ Q ∈ Yr, fiveEnergy d R q f Q ≤
          weightedKinetic d R (psiTildeHot q Ur) f -
            m_res * weightedOccupation (psiTildeHot q Ur) f -
            C_cut * width d J q ^ (d.toNat - 2) * cubeWeight D J f S_ψ) ∧
        (cubeWeight D J f (hotZone d L q M R C₂ u f r) ≤
          C_hz * (width d J q ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, fiveEnergy d R q f Q) := by
  have hρ := Sec1.rhoStarConst_pos d
  let A_pen : ℝ := M_slope + C_cut / rhoStarConst d + 1
  have hA_pos : 0 < A_pen := by dsimp only [A_pen]; positivity
  let c5 : ℝ := 1 / (5 : ℝ) ^ d.toNat
  have hc5_pos : 0 < c5 := by dsimp only [c5]; positivity
  let ε' : ℝ := c5 / (4 * (1 + (11 : ℝ) ^ d.toNat) * A_pen)
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨C_eps, R_eps, hCeps, hReps, htwo_all⟩ := occupation_enlarged_eps d hε'_pos
  let C_vol : ℝ := max C_eps (3 * (6 : ℝ) ^ d.toNat * rhoStarConst d)
  have hCvol_pos : 0 < C_vol := lt_of_lt_of_le hCeps (le_max_left _ _)
  let C₂ : ℝ := max C₂_min (4 * (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) / c5)
  have hC₂_ge_min : C₂_min ≤ C₂ := le_max_left _ _
  have hC₂_ge1 : 1 ≤ C₂ := hCmin.trans hC₂_ge_min
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge1
  let K_occ : ℝ := ε' + (11 : ℝ) ^ d.toNat * (ε' + C_vol / C₂)
  let C_hz : ℝ := (11 : ℝ) ^ d.toNat / C₂ + K_occ / rhoStarConst d + 1
  refine ⟨C₂, R_eps, C_hz, hC₂_ge_min, hReps, by dsimp only [C_hz, K_occ]; positivity, ?_⟩
  intro L q M r _ hL3 hr hrM D J b m_res hJ hb hm_res hR_ge hs₁ u f hf S_ψ hS_sub
  set R := polaronR d (4 / J)
  have hR_pos : 0 < R := polaronR_pos d (by positivity)
  set s₁ := width d J q
  set Yr := hotCubesAt d L q M R C₂ u f r
  set Yz := hotZone d L q M R C₂ u f r
  set Ur := hotCore d L q M R C₂ u f r
  have hYz_corners : Yz ⊆ corners d L q := by
    intro a ha
    obtain ⟨Q, hQ, haQ⟩ := Finset.mem_biUnion.mp ha
    exact neighborhood_subset_corners D.divides
      (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1 haQ
  have hocc_sum : ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
      K_occ * ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
    sum_hotZone_occupation_enlarged_le hε'_pos.le D hJ hb hC₂_pos rfl hR_pos
      hr hrM hf (fun a ha => htwo_all hL3 D hR_ge hs₁ ha f)
  have hYz_card_sum : (Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f) ≤
      ((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
    have hYz_card : (Yz.card : ℝ) ≤ (11 : ℝ) ^ d.toNat * (Yr.card : ℝ) := by
      have hnat : Yz.card ≤ Yr.card * 11 ^ d.toNat := by
        refine Finset.card_biUnion_le.trans ?_
        simpa using Finset.sum_le_sum (s := Yr) fun Q _ =>
          neighborhood_card (d := d) (L := L) (q := q) (r := 5) Q
      have hc : (Yz.card : ℝ) ≤ (Yr.card : ℝ) * (11 : ℝ) ^ d.toNat := by exact_mod_cast hnat
      linarith
    have hYr_sum : (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) ≤
        (1 / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
      have h1 : ∑ _Q ∈ Yr, (C₂ * s₁ ^ d.toNat * nsq f) ≤ ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
        Finset.sum_le_sum fun Q hQ => (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).2.2
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / C₂ by positivity)
      linarith [show (1 / C₂) * ((Yr.card : ℝ) * (C₂ * s₁ ^ d.toNat * nsq f)) =
        (Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f) by field_simp [hC₂_pos.ne']]
    calc
      (Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)
        ≤ ((11 : ℝ) ^ d.toNat * (Yr.card : ℝ)) * (s₁ ^ d.toNat * nsq f) :=
          mul_le_mul_of_nonneg_right hYz_card (mul_nonneg (by positivity) (nsq_nonneg f))
      _ = (11 : ℝ) ^ d.toNat * ((Yr.card : ℝ) * (s₁ ^ d.toNat * nsq f)) := by ring
      _ ≤ (11 : ℝ) ^ d.toNat * ((1 / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q) :=
          mul_le_mul_of_nonneg_left hYr_sum (by positivity)
      _ = ((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by ring
  have hcw_Yz : cubeWeight D J f Yz ≤
      C_hz * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
    have hs₁_pow_pos : 0 < s₁ ^ d.toNat := by positivity
    unfold cubeWeight
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hocc_part : ∑ a ∈ Yz, ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤
        (1 / (rhoStarConst d * s₁ ^ d.toNat)) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hac : a ∈ corners d L q := hYz_corners ha
      have hmb := mean_blockCount_le_occupation_enlarged D hac f
      have heq : ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) =
          (1 / (rhoStarConst d * s₁ ^ d.toNat)) *
            ∑ ξ, ‖f ξ‖ ^ 2 * blockCount (D.χ a) (holes ξ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        unfold Grid.occ; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hmb (by positivity)
    have hcard_part : (Yz.card : ℝ) * nsq f ≤
        ((11 : ℝ) ^ d.toNat / C₂) * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
      have hm := mul_le_mul_of_nonneg_left hYz_card_sum (inv_nonneg.mpr hs₁_pow_pos.le)
      linarith [show (s₁ ^ d.toNat)⁻¹ * ((Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)) =
        (Yz.card : ℝ) * nsq f by field_simp [hs₁_pow_pos.ne'],
        show (s₁ ^ d.toNat)⁻¹ * (((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q) =
          ((11 : ℝ) ^ d.toNat / C₂) * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, fiveEnergy d R q f Q by ring]
    have hocc_part' : (1 / (rhoStarConst d * s₁ ^ d.toNat)) *
        ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
        (K_occ / rhoStarConst d) * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
      have hm := mul_le_mul_of_nonneg_left hocc_sum
        (show 0 ≤ 1 / (rhoStarConst d * s₁ ^ d.toNat) by positivity)
      refine hm.trans (le_of_eq ?_)
      field_simp [hρ.ne', hs₁_pow_pos.ne']
    have hsumK_nn : 0 ≤ ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
      Finset.sum_nonneg fun Q _ => fiveEnergy_nonneg R q f Q
    have h1_nn : 0 ≤ 1 * (s₁ ^ d.toNat)⁻¹ * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by positivity
    dsimp only [C_hz]
    linarith [hocc_part.trans hocc_part']
  refine ⟨?_, hcw_Yz⟩
  have hwocc_le : weightedOccupation (psiTildeHot q Ur) f ≤
      ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    have hsupp_Yz : weightedOccupation (psiTildeHot q Ur) f ≤
        occupation d (Yz.biUnion (cube q)) f := by
      rw [← sum_siteOccupation_eq]
      unfold weightedOccupation
      rw [← Finset.sum_subset (Finset.subset_univ (Yz.biUnion (cube q)))]
      · refine Finset.sum_le_sum fun x _ => ?_
        have hr_mem := psiTildeHot_mem_Icc q Ur x
        have hsq1 : psiTildeHot q Ur x ^ 2 ≤ 1 := by nlinarith [hr_mem.1, hr_mem.2]
        exact mul_le_of_le_one_left (siteOccupation_nonneg x f) hsq1
      · intro x _ hx_not
        have h0 : psiTildeHot q Ur x = 0 := by
          refine (psiHot_eq_one_outside_three D.positive D.divides fun Q hQ hmem => hx_not ?_).2
          have hQc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
          have hxc : Whitney.cornerOf q x ∈ corners d L q := Whitney.cornerOf_mem_corners x
          have hdist3 : torusMaxDist (Whitney.cornerOf q x) Q ≤ 3 * q :=
            (mem_neighborhood_iff D.positive D.divides hQc hxc).mp hmem
          have hmem5 : Whitney.cornerOf q x ∈ neighborhood d q 5 Q :=
            (mem_neighborhood_iff D.positive D.divides hQc hxc).mpr
              (hdist3.trans (Nat.mul_le_mul_right q (by decide : 3 ≤ 5)))
          exact Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q x,
            Finset.mem_biUnion.mpr ⟨Q, hQ, hmem5⟩,
            Whitney.mem_cube_cornerOf D.positive x⟩
        simp [h0]
    refine hsupp_Yz.trans ?_
    have hbiU : occupation d (Yz.biUnion (cube q)) f ≤ ∑ a ∈ Yz, occupation d (cube q a) f := by
      simp_rw [← sum_siteOccupation_eq]
      have hgen : ∀ T : Finset (Sites d L),
          ∑ x ∈ T.biUnion (cube q), siteOccupation x f ≤
            ∑ a ∈ T, ∑ x ∈ cube q a, siteOccupation x f := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hu := Finset.sum_union_inter (s₁ := cube q a) (s₂ := T.biUnion (cube q))
            (f := fun x => siteOccupation x f)
          have hint : 0 ≤ ∑ x ∈ cube q a ∩ T.biUnion (cube q), siteOccupation x f :=
            Finset.sum_nonneg fun x _ => siteOccupation_nonneg x f
          linarith
      exact hgen Yz
    refine hbiU.trans (Finset.sum_le_sum fun a ha => ?_)
    have hac : a ∈ corners d L q := hYz_corners ha
    rw [enlarged_eq_nearCube_one D.positive D.divides hac]
    unfold occupation
    refine Finset.sum_le_sum fun η _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Finset.card_le_card
      (Finset.inter_subset_inter_left (cube_subset_nearCube 1 a))
  have hm_pen : m_res * weightedOccupation (psiTildeHot q Ur) f ≤
      M_slope * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    calc
      m_res * weightedOccupation (psiTildeHot q Ur) f
        ≤ M_slope * weightedOccupation (psiTildeHot q Ur) f :=
          mul_le_mul_of_nonneg_right hm_res (weightedOccupation_nonneg _ _)
      _ ≤ M_slope * ∑ a ∈ Yz, occupation d (enlarged d L q a) f :=
          mul_le_mul_of_nonneg_left hwocc_le hMs
  have hcut_pen : C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ ≤
      C_cut * ((Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)) +
        (C_cut / rhoStarConst d) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
    have hcw_mono : cubeWeight D J f S_ψ ≤ cubeWeight D J f Yz :=
      cubeWeight_mono D hJ f hS_sub
    have hs_pow_le : s₁ ^ (d.toNat - 2) ≤ s₁ ^ d.toNat :=
      pow_le_pow_right₀ hs₁ (Nat.sub_le _ _)
    have h1 : C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ ≤
        C_cut * s₁ ^ d.toNat * cubeWeight D J f Yz := by
      have hcw_nn := cubeWeight_nonneg D hJ f Yz
      calc
        C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ
          ≤ C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f Yz :=
            mul_le_mul_of_nonneg_left hcw_mono (by positivity)
        _ ≤ C_cut * s₁ ^ d.toNat * cubeWeight D J f Yz :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_pow_le hCc) hcw_nn
    refine h1.trans ?_
    unfold cubeWeight
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
    refine add_le_add (le_of_eq (by ring)) ?_
    have hs₁_pow_pos : 0 < s₁ ^ d.toNat := by positivity
    have hocc_part : ∑ a ∈ Yz, ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) ≤
        (1 / (rhoStarConst d * s₁ ^ d.toNat)) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      have hac : a ∈ corners d L q := hYz_corners ha
      have hmb := mean_blockCount_le_occupation_enlarged D hac f
      have heq : ∑ ξ, ‖f ξ‖ ^ 2 * D.occ J a (holes ξ) =
          (1 / (rhoStarConst d * s₁ ^ d.toNat)) *
            ∑ ξ, ‖f ξ‖ ^ 2 * blockCount (D.χ a) (holes ξ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        unfold Grid.occ; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hmb (by positivity)
    have hm := mul_le_mul_of_nonneg_left hocc_part (show 0 ≤ C_cut * s₁ ^ d.toNat by positivity)
    refine hm.trans (le_of_eq ?_)
    field_simp [hρ.ne', hs₁_pow_pos.ne']
  have htot_pen : m_res * weightedOccupation (psiTildeHot q Ur) f +
      C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ ≤
      (c5 / 2) * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
    have hsumK_nn : 0 ≤ ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
      Finset.sum_nonneg fun Q _ => fiveEnergy_nonneg R q f Q
    have hocc_nn : 0 ≤ ∑ a ∈ Yz, occupation d (enlarged d L q a) f :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun _ _ => by positivity
    have hA_le : (M_slope + C_cut / rhoStarConst d) *
        ∑ a ∈ Yz, occupation d (enlarged d L q a) f ≤
        A_pen * K_occ * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
      calc
        (M_slope + C_cut / rhoStarConst d) * ∑ a ∈ Yz, occupation d (enlarged d L q a) f
          ≤ A_pen * ∑ a ∈ Yz, occupation d (enlarged d L q a) f :=
            mul_le_mul_of_nonneg_right (by dsimp only [A_pen]; linarith) hocc_nn
        _ ≤ A_pen * (K_occ * ∑ Q ∈ Yr, fiveEnergy d R q f Q) :=
            mul_le_mul_of_nonneg_left hocc_sum hA_pos.le
        _ = A_pen * K_occ * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by ring
    have hC_le : C_cut * ((Yz.card : ℝ) * (s₁ ^ d.toNat * nsq f)) ≤
        (C_cut * (11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
      have hm := mul_le_mul_of_nonneg_left hYz_card_sum hCc
      linarith [show C_cut * (((11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q) =
        (C_cut * (11 : ℝ) ^ d.toNat / C₂) * ∑ Q ∈ Yr, fiveEnergy d R q f Q by ring]
    have hcoeff_le : A_pen * K_occ + C_cut * (11 : ℝ) ^ d.toNat / C₂ ≤ c5 / 2 := by
      have h1 : A_pen * ((1 + (11 : ℝ) ^ d.toNat) * ε') = c5 / 4 := by
        dsimp only [ε']
        have h11 : (0 : ℝ) < 1 + (11 : ℝ) ^ d.toNat := by positivity
        field_simp [hA_pos.ne', h11.ne']
      have h2 : ((11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol)) / C₂ ≤ c5 / 4 := by
        have hge : 4 * (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) / c5 ≤ C₂ :=
          le_max_right _ _
        rw [div_le_iff₀ hC₂_pos]
        have hm := mul_le_mul_of_nonneg_left hge (show 0 ≤ c5 / 4 by positivity)
        linarith [show (c5 / 4) * (4 * (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) / c5) =
          (11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol) by field_simp [hc5_pos.ne']]
      have hexp : A_pen * K_occ + C_cut * (11 : ℝ) ^ d.toNat / C₂ =
          A_pen * ((1 + (11 : ℝ) ^ d.toNat) * ε') +
            ((11 : ℝ) ^ d.toNat * (C_cut + A_pen * C_vol)) / C₂ := by
        dsimp only [K_occ]
        field_simp [hC₂_pos.ne']
        ring
      linarith
    calc
      m_res * weightedOccupation (psiTildeHot q Ur) f +
          C_cut * s₁ ^ (d.toNat - 2) * cubeWeight D J f S_ψ
        ≤ (A_pen * K_occ + C_cut * (11 : ℝ) ^ d.toNat / C₂) *
            ∑ Q ∈ Yr, fiveEnergy d R q f Q := by
          linarith
      _ ≤ (c5 / 2) * ∑ Q ∈ Yr, fiveEnergy d R q f Q :=
          mul_le_mul_of_nonneg_right hcoeff_le hsumK_nn
  have hwkin_ge : c5 * ∑ Q ∈ Yr, fiveEnergy d R q f Q ≤
      weightedKinetic d R (psiTildeHot q Ur) f := by
    have h := sum_hotCubesAt_le_weightedKinetic D.positive D.divides
      (M := M) (r := r) (R := R) (C₂ := C₂) (u := u) (f := f)
    have hm := mul_le_mul_of_nonneg_left h hc5_pos.le
    refine hm.trans (le_of_eq ?_)
    dsimp only [c5]
    field_simp
    rfl
  have hgoal_eq : (1 / (2 * (5 : ℝ) ^ d.toNat)) = c5 / 2 := by
    dsimp only [c5]; ring
  rw [hgoal_eq]
  linarith

end HotCubes

end Absorb.ZCase
end WeakExchange
