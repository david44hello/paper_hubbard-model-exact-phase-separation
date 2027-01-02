-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Vector-valued cutoff estimates from FixedU.ComplexHot, with a common threshold for all registers.
module

public import FixedU.ComplexOccupancy
public import ExactHubbard.RegisterReduction
public import WeakExchange.AbsorbHot
import all WeakExchange.AbsorbHot
import Mathlib

@[expose] public section
noncomputable section
namespace WeakExchange
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface Filter Topology
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder


namespace Absorb.Heat
open ExactHubbard.Coherent
variable {ι : Type} [Fintype ι]

abbrev Family (ι : Type) (d : Dim) (L : ℕ) := TJConf (Sites d L) → EuclideanSpace ℂ ι

def fiveEnergy (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (q : ℕ)
    (f : Family ι d L) (a : Sites d L) := R^2 * kinetic d (fiveCube d L q a) f

section TwoHoleOccupation

variable {d : Dim} {L : ℕ} [NeZero L]

private lemma ordCost_nn (x y : Sites d L) (f : Family ι d L) :
    0 ≤ ordCost (stdSign _) x y f :=
  Finset.sum_nonneg fun _ _ => Exclusion.ordTerm_nonneg _ _ _ _ _
lemma fiveEnergy_nonneg (R : ℝ) (q : ℕ) (f : Family ι d L) (a : Sites d L) :
    0 ≤ fiveEnergy d R q f a :=
  mul_nonneg (sq_nonneg R) (Finset.sum_nonneg fun e _ => ordCost_nn e.1 e.2 f)

/-- Rescaled `3Q` two-hole bound at the start of Section 6:
`⟨n_{3Q}⟩_f ≤ ε' * 𝒦_Q + C_{ε'} * s₁^d * ‖f‖²`. -/
theorem occupation_enlarged_eps (d : Dim) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ C_eps R_eps : ℝ, 0 < C_eps ∧ 1 ≤ R_eps ∧
      ∀ {L q : ℕ} [NeZero L], 3 ≤ L → ∀ (_ : Grid d L q),
      ∀ {R : ℝ}, R_eps ≤ R → 1 ≤ (q : ℝ) / R →
      ∀ {a : Sites d L}, a ∈ corners d L q → ∀ {ι : Type} [Fintype ι] (f : Family ι d L),
        occupation d (enlarged d L q a) f ≤
          ε' * fiveEnergy d R q f a +
            C_eps * ((q : ℝ) / R) ^ d.toNat * nsq f := by
  have hε_sub : 0 < ε' / (3 : ℝ) ^ d.toNat := div_pos hε' (by positivity)
  obtain ⟨C₀, R₀, hC₀, hR₀, hscalar⟩ := FixedU.complex_cube_occupation d hε_sub
  refine ⟨(3 : ℝ) ^ d.toNat * C₀, R₀, by positivity, hR₀, ?_⟩
  intro L q _ hL3 D R hR hs₁ a ha ι inst f
  have hcube (hL3 : 3 ≤ L) (hqL : q ≤ L) (hR : R₀ ≤ R) (hs : 1 ≤ (q : ℝ) / R)
      (z : Sites d L) (F : Family ι d L) :
      occupation d (cube q z) F ≤ (ε' / (3:ℝ)^d.toNat) * (R^2 * kinetic d (cube q z) F) +
        C₀ * ((q:ℝ)/R)^d.toNat * nsq F := by
    have hi := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      hscalar hL3 hqL hR hs z (coord F i)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,sum_mass] at hi
    rw [← occupation_register,← kinetic_register]
    exact hi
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
    {a : Sites d L} (ha : a ∈ corners d L q) (f : Family ι d L) :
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
    (f : TJConf V → EuclideanSpace ℂ ι) : ℝ :=
  ∑ η, if η x = none then ‖f η‖ ^ 2 else 0

lemma siteOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (x : V)
    (f : TJConf V → EuclideanSpace ℂ ι) : 0 ≤ siteOccupation x f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma sum_siteOccupation_eq (Y : Region d L) (f : Family ι d L) :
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
    (f : TJConf V → EuclideanSpace ℂ ι) : ℝ :=
  ∑ x, φ x ^ 2 * siteOccupation x f

lemma weightedOccupation_nonneg {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (f : TJConf V → EuclideanSpace ℂ ι) : 0 ≤ weightedOccupation φ f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (siteOccupation_nonneg x f)

/-- Ordered bond hopping cost for the one-hole amplitude multiplied by `φ`. -/
def weightedOrdCost {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (φ : V → ℝ) (x y : V) (f : TJConf V → EuclideanSpace ℂ ι) : ℝ :=
  ∑ η, if η x = none then
      (if η y = none then φ x ^ 2 * ‖f η‖ ^ 2
       else (1 / 2) * ‖φ y • f (swapAt x y η) - (φ x * holeSign s x y η) • f η‖ ^ 2)
    else 0

lemma weightedOrdCost_nonneg {V : Type*} [Fintype V] [DecidableEq V] (s : SignRule V)
    (φ : V → ℝ) (x y : V) (f : TJConf V → EuclideanSpace ℂ ι) :
    0 ≤ weightedOrdCost s φ x y f :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- Rescaled weighted kinetic energy `𝒦[φ f]` of Section 4.4 and Section 6. -/
def weightedKinetic (d : Dim) {L : ℕ} [NeZero L] (R : ℝ) (φ : Sites d L → ℝ)
    (f : Family ι d L) : ℝ :=
  R ^ 2 * ∑ e ∈ bonds d L Finset.univ, weightedOrdCost (stdSign _) φ e.1 e.2 f

/-- Hot cubes `𝒴 = {Q ∈ corners : dist(Q) ≤ M ∧ 𝒦_Q ≥ C₂ s₁^d ‖f‖²}`. -/
def hotCubes (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Family ι d L) : Finset (Sites d L) :=
  (corners d L q).filter fun a =>
    withinDist d L q u M a ∧ C₂ * ((q : ℝ) / R) ^ d.toNat * nsq f ≤ fiveEnergy d R q f a

/-- Radius-truncated hot cubes `𝒴_r = {Q ∈ 𝒴 : dist(Q) ≤ r - 8}`. -/
def hotCubesAt (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Family ι d L) (r : ℕ) : Finset (Sites d L) :=
  (hotCubes d L q M R C₂ u f).filter fun a => withinDist d L q u (r - 8) a

/-- Enlarged hot zone `𝒴_r^+`, the `5`-step cube neighborhood of `𝒴_r` (so that every cube
outside `𝒴_r^+` has its entire `5Q` neighborhood disjoint from `supp(ψ̃_r)`). -/
def hotZone (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Family ι d L) (r : ℕ) : Finset (Sites d L) :=
  (hotCubesAt d L q M R C₂ u f r).biUnion (neighborhood d q 5)

/-- Core site region `⋃_{Q ∈ 𝒴_r} 5Q` on which `ψ̃_r = 1`. -/
def hotCore (d : Dim) (L q M : ℕ) [NeZero L] (R C₂ : ℝ)
    (u : Sites d L → Kind) (f : Family ι d L) (r : ℕ) : Region d L :=
  (hotCubesAt d L q M R C₂ u f r).biUnion (fiveCube d L q)

/-- Any site where `psiTildeHot ≠ 0` (or `psiHot ≠ 1`) belongs to a cube within `3` steps
of `𝒴_r` (and hence in `hotZone`). -/
lemma cornerOf_mem_neighborhood_three_of_hotAngle_ne_zero (hq : 0 < q) (hL : q ∣ L)
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Family ι d L} {x : Sites d L}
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
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Family ι d L} {x : Sites d L}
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
    {M r : ℕ} (hr : 8 ≤ r) {R C₂ : ℝ} {u : Sites d L → Kind} {f : Family ι d L}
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
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Family ι d L}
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
    {M r : ℕ} {R C₂ : ℝ} {u : Sites d L → Kind} {f : Family ι d L} :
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
end HotCubes
end Absorb.Heat
end WeakExchange
