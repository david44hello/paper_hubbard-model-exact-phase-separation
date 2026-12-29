-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Joining
public import WeakExchange.CellSurface
public import WeakExchange.WhitneyGrid
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open FixedU.BeforeCut HubbardCoexistence.Phys HubbardSurface
open scoped InnerProductSpace

namespace Low

/-! ### Translated grid regions, shift laws, and surface cubes (Section 6) -/

section Geometry
variable {d : Dim} {L q : ℕ} [NeZero L]

/-- Rescaled cube side `s₁ = q / R` in units of `R = polaronR d U`. -/
def cubeSide (d : Dim) (U : ℝ) (q : ℕ) : ℝ :=
  (q : ℝ) / polaronR d U

/-- A region `O` that is a union of `q`-cubes of the regular torus grid. -/
def GridRegion (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (O : SetOfSites d L) : Prop :=
  ∃ S ⊆ corners d L q, O = S.biUnion (cube q)

/-- The translated grid region `A = O + τ` for a lattice shift `τ ∈ [0, q)^d`. -/
def translated (O : SetOfSites d L) (τ : CellSurface.ShiftDraw d q) : SetOfSites d L :=
  CellSurface.shiftRegion O (CellSurface.shiftSite τ)

/-- Surface cubes `𝒬_O` at distance at most `2 s₁` (`2 q` lattice sites) from `∂O`. -/
abbrev surfaceCubes (d : Dim) {L : ℕ} [NeZero L] (q : ℕ) (O : SetOfSites d L) :
    SetOfSites d L :=
  WeakExchange.surfaceCubes d q O

/-- Exact probability law of the translated region `A = O + τ` under any
independent coordinate shift law `w` satisfying `ShiftWeights d.toNat q M w`. -/
def regionLaw {M : ℝ} {w : Fin d.toNat → Fin q → ℝ}
    (hw : CellSurface.ShiftWeights d.toNat q M w) (O : SetOfSites d L) :
    Law (SetOfSites d L) :=
  (CellSurface.shiftProdLaw hw).map (translated O)

/-- Translated region law under the uniform shift distribution on `[0, q)^d` (`M = 1`). -/
def uniformRegionLaw (hq : 0 < q) (O : SetOfSites d L) : Law (SetOfSites d L) :=
  regionLaw (CellSurface.uniformShiftWeights_valid d.toNat hq) O

/-- Translated region law under the Section 7.2 quartic shift distribution (`M = 2`). -/
def quarticRegionLaw (hq : 2 ≤ q) (O : SetOfSites d L) : Law (SetOfSites d L) :=
  regionLaw (CellSurface.quarticShiftWeights_valid d.toNat hq) O

lemma cubeSide_eq_width (d : Dim) {U : ℝ} (hU : U ≠ 0) (q : ℕ) :
    cubeSide d U q = width d (exchangeJ U) q := by
  unfold cubeSide width
  have hinv : 4 / exchangeJ U = U := by
    unfold exchangeJ
    field_simp
  rw [hinv]

lemma gridRegion_empty (d : Dim) (q : ℕ) : GridRegion d q (∅ : SetOfSites d L) :=
  ⟨∅, Finset.empty_subset _, by simp⟩

lemma gridRegion_univ (d : Dim) {q : ℕ} (hq : 0 < q) :
    GridRegion d q (Finset.univ : SetOfSites d L) := by
  refine ⟨corners d L q, Finset.Subset.refl _, ?_⟩
  symm
  exact Finset.eq_univ_of_forall fun x =>
    Finset.mem_biUnion.mpr ⟨_, Whitney.cornerOf_mem_corners x, Whitney.mem_cube_cornerOf hq x⟩

lemma gridRegion_compl {q : ℕ} (hq : 0 < q) (hL : q ∣ L) {O : SetOfSites d L}
    (hO : GridRegion d q O) : GridRegion d q Oᶜ := by
  obtain ⟨S, hS, rfl⟩ := hO
  refine ⟨corners d L q \ S, Finset.sdiff_subset, ?_⟩
  ext x
  simp only [Finset.mem_compl, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · intro hx
    refine ⟨Whitney.cornerOf q x, ⟨Whitney.cornerOf_mem_corners x, ?_⟩,
      Whitney.mem_cube_cornerOf hq x⟩
    intro hcS
    exact hx ⟨Whitney.cornerOf q x, hcS, Whitney.mem_cube_cornerOf hq x⟩
  · rintro ⟨a, ⟨haC, haS⟩, hxa⟩ ⟨b, hbS, hxb⟩
    have hab : a = b :=
      (Whitney.eq_cornerOf_of_mem_cube hL haC hxa).trans
        (Whitney.eq_cornerOf_of_mem_cube hL (hS hbS) hxb).symm
    exact haS (hab ▸ hbS)

@[simp]
lemma card_translated (O : SetOfSites d L) (τ : CellSurface.ShiftDraw d q) :
    (translated O τ).card = O.card :=
  Finset.card_image_of_injective O (add_left_injective _)

@[simp]
lemma regionVol_translated (U : ℝ) (O : SetOfSites d L) (τ : CellSurface.ShiftDraw d q) :
    regionVol (d := d) U (translated O τ) = regionVol (d := d) U O := by
  simp [regionVol, card_translated]

lemma regionLaw_mean {M : ℝ} {w : Fin d.toNat → Fin q → ℝ}
    (hw : CellSurface.ShiftWeights d.toNat q M w) (O : SetOfSites d L)
    (f : SetOfSites d L → ℝ) :
    (regionLaw hw O).mean f =
      (CellSurface.shiftProdLaw hw).mean (fun τ => f (translated O τ)) :=
  Law.mean_map _ _ _

@[simp]
lemma regionLaw_regionVol {M : ℝ} {w : Fin d.toNat → Fin q → ℝ}
    (hw : CellSurface.ShiftWeights d.toNat q M w) (U : ℝ) (O : SetOfSites d L) :
    (regionLaw hw O).mean (regionVol (d := d) U) = regionVol (d := d) U O := by
  rw [regionLaw_mean]
  simp_rw [regionVol_translated]
  exact Law.mean_const _ _

omit [NeZero L] in
private lemma adj_sub_right {x y v : V d L}
    (h : (torusGraph d.toNat L).Adj x y) :
    (torusGraph d.toNat L).Adj (x - v) (y - v) := by
  rcases h with ⟨hne, j, hstep⟩
  refine ⟨fun heq => hne (sub_left_injective heq), j, ?_⟩
  rcases hstep with hplus | hminus
  · left; rw [hplus]; abel
  · right; rw [hminus]; abel

private lemma mem_rim_shiftRegion {O : SetOfSites d L} {v y : V d L}
    (hy : y ∈ rim d (CellSurface.shiftRegion O v)) :
    y - v ∈ rim d O := by
  obtain ⟨⟨u₁, u₂⟩, hbd, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hbd
  obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hprod
  refine Finset.mem_image.mpr ⟨(u₁ - v, u₂ - v), ?_, rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, adj_sub_right hadj⟩
  · exact CellSurface.mem_shiftRegion.mp hu₁
  · rw [Finset.mem_compl] at hu₂ ⊢
    exact fun h => hu₂ (CellSurface.mem_shiftRegion.mpr h)

/-- Every site within lattice distance `r ≤ q` of `∂(O + τ)` lies in a cube of `surfaceCubes d q O`. -/
theorem strip_subset_surfaceCubes (hq : 0 < q) {r : ℝ} (hrq : r ≤ (q : ℝ))
    (O : SetOfSites d L) (τ : CellSurface.ShiftDraw d q) :
    let A := translated O τ
    thicken d r (rim d A ∪ rim d Aᶜ) ⊆ (surfaceCubes d q O).biUnion (cube q) := by
  dsimp only
  intro x hx
  obtain ⟨_, y, hy_union, hxy⟩ := Finset.mem_filter.mp hx
  let v := CellSurface.shiftSite (L := L) τ
  have hyv_mem : y - v ∈ rim d O ∪ rim d Oᶜ := by
    rcases Finset.mem_union.mp hy_union with hyA | hyAc
    · exact Finset.mem_union_left _ (mem_rim_shiftRegion hyA)
    · rw [translated, ← CellSurface.shiftRegion_compl] at hyAc
      exact Finset.mem_union_right _ (mem_rim_shiftRegion hyAc)
  have hv_dist : torusMaxDist y (y - v) ≤ q := by
    have h0 : torusMaxDist y (y - v) = torusMaxDist v 0 := by
      have h1 := Whitney.torusMaxDist_sub_right y (y - v) (y - v)
      simpa only [sub_sub_cancel, sub_self] using h1.symm
    rw [h0, Whitney.torusMaxDist_eq_sup_coordDist]
    refine Finset.sup_le fun i _ => ?_
    unfold Whitney.coordDist
    simp only [Pi.zero_apply, sub_zero, v, CellSurface.shiftSite]
    exact (min_le_left _ _).trans ((ZMod.val_natCast L (τ i).val).le.trans
      ((Nat.mod_le _ _).trans (τ i).isLt.le))
  have hx_dist : (torusMaxDist x (y - v) : ℝ) ≤ 2 * (q : ℝ) := by
    have htri : (torusMaxDist x (y - v) : ℝ) ≤
        (torusMaxDist x y : ℝ) + (torusMaxDist y (y - v) : ℝ) := by
      exact_mod_cast Whitney.torusMaxDist_triangle x y (y - v)
    have hv_r : (torusMaxDist y (y - v) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hv_dist
    linarith
  have hx_th : x ∈ thicken d (2 * (q : ℝ)) (rim d O ∪ rim d Oᶜ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, y - v, hyv_mem, hx_dist⟩
  refine Finset.mem_biUnion.mpr ⟨Whitney.cornerOf q x, ?_, Whitney.mem_cube_cornerOf hq x⟩
  exact Finset.mem_filter.mpr ⟨Whitney.cornerOf_mem_corners x,
    ⟨x, Finset.mem_inter.mpr ⟨Whitney.mem_cube_cornerOf hq x, hx_th⟩⟩⟩

/-- Surface area bound `(s₁^(d - 1) * n_O) ≤ V / s₁` for any grid region on a `q`-divisible torus. -/
lemma surfaceArea_le_volume (hq : 0 < q) (hL : q ∣ L) {U : ℝ} (hU : 0 < U)
    (O : SetOfSites d L) :
    cubeSide d U q ^ (d.toNat - 1) * ((surfaceCubes d q O).card : ℝ) ≤
      volume d U L / cubeSide d U q := by
  have hR : 0 < polaronR d U := polaronR_pos d hU
  have hs₁ : 0 < cubeSide d U q := by
    unfold cubeSide; positivity
  rw [le_div_iff₀ hs₁]
  have hpow : cubeSide d U q ^ (d.toNat - 1) * ((surfaceCubes d q O).card : ℝ) * cubeSide d U q =
      ((surfaceCubes d q O).card : ℝ) * cubeSide d U q ^ d.toNat := by
    have hd : d.toNat - 1 + 1 = d.toNat := by
      have := Whitney.dim_toNat_pos d; omega
    calc cubeSide d U q ^ (d.toNat - 1) * ((surfaceCubes d q O).card : ℝ) * cubeSide d U q
        = ((surfaceCubes d q O).card : ℝ) * (cubeSide d U q ^ (d.toNat - 1) * cubeSide d U q) := by
          ring
      _ = ((surfaceCubes d q O).card : ℝ) * cubeSide d U q ^ d.toNat := by
          rw [← pow_succ, hd]
  rw [hpow]
  have hcard_le : (surfaceCubes d q O).card ≤ (corners d L q).card :=
    Finset.card_filter_le _ _
  have htot : (corners d L q).card * q ^ d.toNat ≤ torusSites d L := by
    rw [card_corners d hL, ← Nat.mul_pow, Nat.div_mul_cancel hL]
    simp [torusSites]
  have htot_r : ((surfaceCubes d q O).card : ℝ) * (q : ℝ) ^ d.toNat ≤ (torusSites d L : ℝ) := by
    have h1 : (surfaceCubes d q O).card * q ^ d.toNat ≤ torusSites d L :=
      (Nat.mul_le_mul_right _ hcard_le).trans htot
    exact_mod_cast h1
  unfold cubeSide volume
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right htot_r (by positivity)

private lemma dvd_sub_nat_of_dvd_L {q : ℕ} (hL : q ∣ L) (z : ZMod L) (k : ℕ)
    (hk : k < q) (hdvd : q ∣ (z - (k : ZMod L)).val) :
    k = z.val % q := by
  have hqL : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hL
  have hzL : z.val < L := ZMod.val_lt z
  by_cases hle : k ≤ z.val
  · have hsub : (z - (k : ZMod L)).val = z.val - k := by
      have hcast : ((z.val - k : ℕ) : ZMod L) = z - (k : ZMod L) := by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hsub] at hdvd
    obtain ⟨m, hm⟩ := hdvd
    have hz : z.val = q * m + k := by omega
    rw [hz, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hk]
  · exfalso
    have hgt : z.val < k := Nat.lt_of_not_le hle
    have hsub : (z - (k : ZMod L)).val = L + z.val - k := by
      have h1 : L + z.val - k < L := by omega
      have hcast : ((L + z.val - k : ℕ) : ZMod L) = z - (k : ZMod L) := by
        have hle' : k ≤ L + z.val := by omega
        rw [Nat.cast_sub hle', Nat.cast_add, ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
      rw [← hcast, ZMod.val_natCast_of_lt h1]
    rw [hsub] at hdvd
    obtain ⟨m, hm⟩ := hdvd
    obtain ⟨n, rfl⟩ := hL
    have heq : q * n + z.val = q * m + k := by omega
    have hmod := congrArg (· % q) heq
    rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (hgt.trans hk), Nat.mod_eq_of_lt hk] at hmod
    omega

private lemma gridRegion_step_div {q : ℕ} (hq : 0 < q) (hL : q ∣ L)
    {O : SetOfSites d L} (hO : GridRegion d q O) {z : V d L} {j : Fin d.toNat}
    (hdiff : ¬ (z ∈ O ↔ z + Pi.single j 1 ∈ O)) :
    q ∣ (z j + 1).val := by
  obtain ⟨S, hS, rfl⟩ := hO
  have hmem_iff : ∀ u : V d L, u ∈ S.biUnion (cube q) ↔ Whitney.cornerOf q u ∈ S := by
    intro u
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a, haS, hua⟩
      rwa [← Whitney.eq_cornerOf_of_mem_cube hL (hS haS) hua]
    · intro hc
      exact ⟨Whitney.cornerOf q u, hc, Whitney.mem_cube_cornerOf hq u⟩
  rw [hmem_iff, hmem_iff] at hdiff
  have hne : Whitney.cornerOf q z ≠ Whitney.cornerOf q (z + Pi.single j 1) :=
    fun heq => hdiff (by rw [heq])
  have hj_ne : (Whitney.cornerOf q z j).val ≠ (Whitney.cornerOf q (z + Pi.single j 1) j).val := by
    intro heq_j
    apply hne
    funext i
    by_cases hij : i = j
    · subst hij
      exact ZMod.val_injective L heq_j
    · simp [Whitney.cornerOf, Pi.single_eq_of_ne hij]
  rw [Whitney.cornerOf_val, Whitney.cornerOf_val, Pi.add_apply, Pi.single_eq_same] at hj_ne
  by_cases hwrap : (z j).val + 1 = L
  · have h0 : z j + 1 = 0 := by
      have : z j + 1 = (((z j).val + 1 : ℕ) : ZMod L) := by simp
      rw [this, hwrap, ZMod.natCast_self]
    rw [h0, ZMod.val_zero]
    exact dvd_zero q
  · have hlt : (z j).val + 1 < L := by have := ZMod.val_lt (z j); omega
    have hval : (z j + 1).val = (z j).val + 1 := by
      have : z j + 1 = (((z j).val + 1 : ℕ) : ZMod L) := by simp
      rw [this, ZMod.val_natCast_of_lt hlt]
    rw [hval] at hj_ne ⊢
    by_contra hndvd
    have hmod : ((z j).val + 1) % q = (z j).val % q + 1 := by
      have hrem_lt : (z j).val % q + 1 < q := by
        have hlt_mod : (z j).val % q < q := Nat.mod_lt _ hq
        by_contra hge
        have heq_q : (z j).val % q + 1 = q := by omega
        have hd : q ∣ (z j).val + 1 := by
          have := Nat.div_add_mod (z j).val q
          refine ⟨(z j).val / q + 1, ?_⟩
          linarith
        exact hndvd hd
      have h1 : (z j).val + 1 = q * ((z j).val / q) + ((z j).val % q + 1) := by
        have := Nat.div_add_mod (z j).val q
        omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
    have hdiv_eq : ((z j).val + 1) / q = (z j).val / q := by
      have h1 := Nat.div_add_mod ((z j).val + 1) q
      have h2 := Nat.div_add_mod (z j).val q
      rw [hmod] at h1
      have : q * (((z j).val + 1) / q) = q * ((z j).val / q) := by omega
      exact Nat.eq_of_mul_eq_mul_left hq this
    exact hj_ne (by rw [hdiv_eq])

private lemma mem_arc_of_coordDist_le {m₀ : ℕ} (a z₀ : ZMod L)
    (hd : Whitney.coordDist a z₀ ≤ m₀) :
    z₀ ∈ (Finset.range (2 * m₀ + 1)).image (fun m : ℕ => a + (m : ZMod L) - (m₀ : ZMod L)) := by
  unfold Whitney.coordDist at hd
  by_cases hle : (a - z₀).val ≤ L - (a - z₀).val
  · rw [Nat.min_eq_left hle] at hd
    let t := (a - z₀).val
    have ht : t ≤ m₀ := hd
    refine Finset.mem_image.mpr ⟨m₀ - t, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub ht]
    have hcast : (t : ZMod L) = a - z₀ := by
      dsimp [t]; exact ZMod.natCast_zmod_val _
    rw [hcast]; ring
  · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at hd
    by_cases h0 : (a - z₀).val = 0
    · have heq : a = z₀ := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0)
      refine Finset.mem_image.mpr ⟨m₀, Finset.mem_range.mpr (by omega), ?_⟩
      rw [heq]; ring
    · let t := L - (a - z₀).val
      have ht : t ≤ m₀ := hd
      refine Finset.mem_image.mpr ⟨m₀ + t, Finset.mem_range.mpr (by omega), ?_⟩
      have hsumL : (a - z₀) + (t : ZMod L) = 0 := by
        have hlt := ZMod.val_lt (a - z₀)
        have h1 : (a - z₀) + (t : ZMod L) = (((a - z₀).val + t : ℕ) : ZMod L) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [h1, show (a - z₀).val + t = L by dsimp [t]; omega, ZMod.natCast_self]
      rw [Nat.cast_add]
      linear_combination hsumL

/-- Section 6 boundary hitting probability bound: under any `ShiftWeights d.toNat q M w`
and `GridRegion d q O` (`0 < q`, `q ∣ L`), a fixed site `x` lies within lattice distance `r`
of `∂(O + τ)` with probability at most `3 * d * M * (r + 1) / q`. -/
theorem prob_near_boundary_le (hq : 0 < q) (hL : q ∣ L)
    {M : ℝ} {w : Fin d.toNat → Fin q → ℝ} (hw : CellSurface.ShiftWeights d.toNat q M w)
    {O : SetOfSites d L} (hO : GridRegion d q O) (r : ℕ) (x : V d L) :
    (regionLaw hw O).mean
      (fun A => if x ∈ thicken d (r : ℝ) (rim d A ∪ rim d Aᶜ) then (1 : ℝ) else 0) ≤
      3 * (d.toNat : ℝ) * M * ((r : ℝ) + 1) / (q : ℝ) := by
  rw [regionLaw_mean]
  let S_1d (j : Fin d.toNat) : Finset (ZMod L) :=
    (Finset.range (2 * (r + 1) + 1)).image (fun m : ℕ =>
      (x j + 1) + (m : ZMod L) - ((r + 1 : ℕ) : ZMod L))
  let Bad (j : Fin d.toNat) : Finset (Fin q) :=
    Finset.univ.filter fun k : Fin q => ∃ z₀ ∈ S_1d j, q ∣ (z₀ - (k.val : ZMod L)).val
  have hpt : ∀ τ : CellSurface.ShiftDraw d q,
      (if x ∈ thicken d (r : ℝ) (rim d (translated O τ) ∪ rim d (translated O τ)ᶜ)
        then (1 : ℝ) else 0) ≤
      ∑ j : Fin d.toNat, if τ j ∈ Bad j then (1 : ℝ) else 0 := by
    intro τ
    by_cases hx : x ∈ thicken d (r : ℝ) (rim d (translated O τ) ∪ rim d (translated O τ)ᶜ)
    · rw [ite_eq_left hx]
      obtain ⟨_, y, hy_union, hxy⟩ := Finset.mem_filter.mp hx
      have hxy_nat : torusMaxDist x y ≤ r := Nat.cast_le.mp hxy
      let A := translated O τ
      have hstep_y : ∃ (w' : V d L), ¬ (y ∈ A ↔ w' ∈ A) ∧ (torusGraph d.toNat L).Adj y w' := by
        rcases Finset.mem_union.mp hy_union with hyA | hyAc
        · obtain ⟨⟨u₁, u₂⟩, hbd, rfl⟩ := Finset.mem_image.mp hyA
          obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hbd
          obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hprod
          exact ⟨u₂, fun h => (Finset.mem_compl.mp hu₂) (h.mp hu₁), hadj⟩
        · obtain ⟨⟨u₁, u₂⟩, hbd, rfl⟩ := Finset.mem_image.mp hyAc
          obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hbd
          obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hprod
          rw [compl_compl] at hu₂
          exact ⟨u₂, fun h => (Finset.mem_compl.mp hu₁) (h.mpr hu₂), hadj⟩
      obtain ⟨w', hdiff_yw, ⟨_, j, hstep⟩⟩ := hstep_y
      have hex_base : ∃ base : V d L, ¬ (base ∈ A ↔ base + Pi.single j 1 ∈ A) ∧
          Whitney.coordDist (x j + 1) (base j + 1) ≤ r + 1 := by
        rcases hstep with hplus | hminus
        · refine ⟨y, ?_, ?_⟩
          · rwa [← hplus]
          · have hcd_shift : Whitney.coordDist (x j + 1) (y j + 1) =
                Whitney.coordDist (x j) (y j) := by
              unfold Whitney.coordDist
              have : (x j + 1) - (y j + 1) = x j - y j := by ring
              rw [this]
            rw [hcd_shift]
            exact ((Whitney.coordDist_le_torusMaxDist x y j).trans hxy_nat).trans (by omega)
        · refine ⟨w', ?_, ?_⟩
          · rw [← hminus]
            exact fun h => hdiff_yw h.symm
          · have hj_eq : w' j + 1 = y j := by
              have hj := congrFun hminus j
              simp only [Pi.add_apply, Pi.single_eq_same] at hj
              exact hj.symm
            rw [hj_eq]
            have h1 := Whitney.coordDist_triangle (x j + 1) (x j) (y j)
            have h2 : Whitney.coordDist (x j + 1) (x j) ≤ 1 := by
              unfold Whitney.coordDist
              rw [add_sub_cancel_left, ← Nat.cast_one]
              exact (min_le_left _ _).trans
                ((ZMod.val_natCast L 1).le.trans (Nat.mod_le 1 L))
            have h3 : Whitney.coordDist (x j) (y j) ≤ r :=
              (Whitney.coordDist_le_torusMaxDist x y j).trans hxy_nat
            omega
      obtain ⟨base, hbase_A, hcd_base⟩ := hex_base
      let v := CellSurface.shiftSite (L := L) τ
      have hbase_O : ¬ (base - v ∈ O ↔ (base - v) + Pi.single j 1 ∈ O) := by
        have h1 : base ∈ A ↔ base - v ∈ O := CellSurface.mem_shiftRegion
        have h2 : base + Pi.single j 1 ∈ A ↔ (base - v) + Pi.single j 1 ∈ O := by
          rw [show (base - v) + Pi.single j 1 = (base + Pi.single j 1) - v by abel]
          exact CellSurface.mem_shiftRegion
        rwa [h1, h2] at hbase_A
      have hdvd := gridRegion_step_div hq hL hO hbase_O
      have hsub_eq : (base - v) j + 1 = (base j + 1) - ((τ j).val : ZMod L) := by
        simp only [Pi.sub_apply, v, CellSurface.shiftSite]
        ring
      rw [hsub_eq] at hdvd
      have hmem_S : base j + 1 ∈ S_1d j := mem_arc_of_coordDist_le (x j + 1) (base j + 1) hcd_base
      have hmem_Bad : τ j ∈ Bad j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, base j + 1, hmem_S, hdvd⟩
      have hterm : (1 : ℝ) ≤ if τ j ∈ Bad j then (1 : ℝ) else 0 := by simp [hmem_Bad]
      exact hterm.trans (Finset.single_le_sum
        (f := fun i : Fin d.toNat => if τ i ∈ Bad i then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j))
    · rw [ite_eq_right hx]
      exact Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have hBad_card : ∀ j : Fin d.toNat, (Bad j).card ≤ 3 * (r + 1) := by
    intro j
    let proj : ZMod L → Fin q := fun z₀ => ⟨z₀.val % q, Nat.mod_lt _ hq⟩
    have hsub : Bad j ⊆ (S_1d j).image proj := by
      intro k hk
      obtain ⟨_, z₀, hz₀, hdvd⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_image.mpr ⟨z₀, hz₀, ?_⟩
      ext
      exact (dvd_sub_nat_of_dvd_L hL z₀ k.val k.isLt hdvd).symm
    calc (Bad j).card
        ≤ ((S_1d j).image proj).card := Finset.card_le_card hsub
      _ ≤ (S_1d j).card := Finset.card_image_le
      _ ≤ (Finset.range (2 * (r + 1) + 1)).card := Finset.card_image_le
      _ = 2 * (r + 1) + 1 := Finset.card_range _
      _ ≤ 3 * (r + 1) := by omega
  have hM_nn : 0 ≤ M / (q : ℝ) :=
    (hw.nonneg ⟨0, Whitney.dim_toNat_pos d⟩ ⟨0, hq⟩).trans
      (hw.le_bound ⟨0, Whitney.dim_toNat_pos d⟩ ⟨0, hq⟩)
  calc (CellSurface.shiftProdLaw hw).mean
        (fun τ => if x ∈ thicken d (r : ℝ) (rim d (translated O τ) ∪ rim d (translated O τ)ᶜ)
          then (1 : ℝ) else 0)
      ≤ (CellSurface.shiftProdLaw hw).mean
          (fun τ => ∑ j : Fin d.toNat, if τ j ∈ Bad j then (1 : ℝ) else 0) :=
        Law.mean_le _ fun τ _ => hpt τ
    _ = ∑ j : Fin d.toNat,
          (CellSurface.shiftProdLaw hw).mean (fun τ => if τ j ∈ Bad j then (1 : ℝ) else 0) :=
        Law.mean_sum _ _ _
    _ = ∑ j : Fin d.toNat, ∑ k : Fin q, w j k * (if k ∈ Bad j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact CellSurface.shiftProdLaw_mean_coord hw j (fun k => if k ∈ Bad j then 1 else 0)
    _ ≤ ∑ _j : Fin d.toNat, ((3 * (r + 1) : ℕ) : ℝ) * (M / (q : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 : (∑ k : Fin q, w j k * (if k ∈ Bad j then (1 : ℝ) else 0)) =
            ∑ k ∈ Bad j, w j k := by
          simp_rw [mul_boole]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1]
        calc ∑ k ∈ Bad j, w j k
            ≤ ∑ _k ∈ Bad j, (M / (q : ℝ)) := Finset.sum_le_sum fun k _ => hw.le_bound j k
          _ = ((Bad j).card : ℝ) * (M / (q : ℝ)) := by simp
          _ ≤ ((3 * (r + 1) : ℕ) : ℝ) * (M / (q : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hBad_card j)) hM_nn
    _ = 3 * (d.toNat : ℝ) * M * ((r : ℝ) + 1) / (q : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Geometry

/-- `Interaction.Limit` forces `E 0 = 0` at every positive repulsion `U`. -/
theorem limit_zero {d : Dim} {Z : Interaction d} {U a₀ : ℝ} {E : ℝ → ℝ}
    (hU : 0 < U) (hlim : Z.Limit U a₀ E) : E 0 = 0 := by
  by_contra hne
  have habs : 0 < |E 0| := abs_pos.mpr hne
  let η := |E 0| / 2
  have hη : 0 < η := half_pos habs
  let R := polaronR d U
  have hR : 0 < R := HubbardSurface.polaronR_pos d hU
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(R ^ d.toNat)) (R ^ d.toNat) :=
    ⟨neg_nonpos.mpr (by positivity), by positivity⟩
  obtain ⟨τ, hτ, hev_lim⟩ := hlim.2 0 h0_mem (η / 2) (half_pos hη)
  have hev_bulk := hlim.1 ((η / 2) / R ^ (d.toNat + 2)) (by positivity)
  obtain ⟨n, hn_lim, hn_bulk⟩ :=
    ((side_top.eventually hev_lim).and (side_top.eventually hev_bulk)).exists
  let L := side n
  have hsz : IsEvenTorusSize L := side_size n
  let _ : NeZero L := ⟨even_size_ne_zero hsz⟩
  let N := torusSites d L
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hL0 : 0 < L := by have := hsz.1; omega
    dsimp [N]; unfold torusSites; positivity
  have hN2 : N ≤ 2 * N := Nat.le_mul_of_pos_left N (by norm_num)
  have hdiff0 : |((N : ℝ) - (N : ℕ)) / volume d U L - 0| < τ := by
    simpa using hτ
  have h1 := hn_lim hsz N hN2 hdiff0
  have h2 := hn_bulk hsz
  have hrew : R ^ 2 * (Z.minimum U L N + a₀ * exchangeJ U * (N : ℝ) +
      2 * d.toReal * ((N : ℝ) - (N : ℕ))) / volume d U L =
      R ^ (d.toNat + 2) * (Z.minimum U L N / (N : ℝ) + a₀ * exchangeJ U) := by
    unfold volume
    dsimp only [N, R]
    have hR_ne : polaronR d U ≠ 0 := hR.ne'
    have hN_ne : (torusSites d L : ℝ) ≠ 0 := hN_pos.ne'
    rw [sub_self, mul_zero, add_zero, pow_add]
    field_simp
  change |R ^ 2 * (Z.minimum U L N + a₀ * exchangeJ U * (N : ℝ) +
      2 * d.toReal * ((N : ℝ) - (N : ℕ))) / volume d U L - E 0| ≤ η / 2 at h1
  rw [hrew] at h1
  have hmul : |R ^ (d.toNat + 2) * (Z.minimum U L N / (N : ℝ) + a₀ * exchangeJ U)| ≤ η / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < R ^ (d.toNat + 2))]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have htot : |E 0| ≤ η := by
    calc |E 0|
        = |R ^ (d.toNat + 2) * (Z.minimum U L N / (N : ℝ) + a₀ * exchangeJ U) -
            (R ^ (d.toNat + 2) * (Z.minimum U L N / (N : ℝ) + a₀ * exchangeJ U) - E 0)| := by
          ring_nf
      _ ≤ |R ^ (d.toNat + 2) * (Z.minimum U L N / (N : ℝ) + a₀ * exchangeJ U)| +
            |R ^ (d.toNat + 2) * (Z.minimum U L N / (N : ℝ) + a₀ * exchangeJ U) - E 0| :=
          abs_sub _ _
      _ ≤ η / 2 + η / 2 := add_le_add hmul h1
      _ = η := add_halves η
  dsimp [η] at htot
  linarith

section Witnesses

/-- Unperturbed doublon-conserving interaction with `Z' = 0` and `Z'' = 0`. -/
def zeroInteraction (d : Dim) : Interaction d where
  short := fun _ => []
  tail := fun _ => []

@[simp]
lemma restrict_nil (d : Dim) (L : ℕ) [NeZero L] :
    restrict (d := d) (fun _ => []) L = 0 := by
  ext S ψ
  simp [restrict, localTerm]

@[simp]
lemma zeroInteraction_term (d : Dim) (L : ℕ) [NeZero L] :
    (zeroInteraction d).term L = 0 := by
  simp [Interaction.term, zeroInteraction]

/-- `zeroInteraction d` satisfies `Interaction.Bounds U C₀ ε` for all `U > 0`, `C₀ ≥ 0`, `ε ≥ 0`. -/
theorem zeroInteraction_bounds (d : Dim) {U C₀ ε : ℝ}
    (hU : 0 < U) (hC : 0 ≤ C₀) (hε : 0 ≤ ε) :
    (zeroInteraction d).Bounds U C₀ ε := by
  have hgood : ∀ (L : ℕ) [NeZero L], GoodTerms (0 : Family d L) := by
    intro L _
    refine ⟨?_, ?_, ?_⟩
    · intro S
      exact ⟨fun h => (h rfl).elim, by simp [OutsideCommute, Commute, SemiconjBy],
        Commute.zero_left _⟩
    · intro S x y
      simp
    · intro t u _ S ψ
      ext X
      simp [Spin.pull_apply]
  refine ⟨by simp [zeroInteraction, Shapes], by simp [zeroInteraction, Shapes], ?_⟩
  refine Eventually.of_forall fun L => ?_
  intro _ _
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hU
  dsimp [Interaction.BoundsAt,zeroInteraction]
  rw [restrict_nil]
  refine ⟨hgood L, hgood L, ?_, ?_⟩
  · intro S
    refine ⟨fun _ => rfl, ?_, Commute.zero_left _, fun _ _ _ => rfl⟩
    simpa [onorm] using mul_nonneg hC hj.le
  · intro x
    simpa [onorm] using mul_nonneg hε hj.le

/-- Existence of the global Fock-space minimum `Lowest Z U a₀ μ L p` and an attaining unit vector. -/
theorem exists_lowest (d : Dim) (Z : Interaction d) {U : ℝ} (hU : 0 < U)
    (a₀ μ : ℝ) (L : ℕ) [NeZero L] :
    ∃ p : ℝ, Lowest Z U a₀ μ L p ∧
      ∃ φ : Vec d L, ‖φ‖ = 1 ∧ grand Z U a₀ μ Finset.univ 0 φ = -p * volume d U L := by
  let g : Vec d L → ℝ := grand Z U a₀ μ Finset.univ 0
  have hcont_exp : ∀ T : Op d L, Continuous (fun ψ : Vec d L => expect T ψ) := by
    intro T
    have hT : Continuous T := T.continuous_of_finiteDimensional
    exact Complex.continuous_re.comp (continuous_id.inner hT)
  have hcont : Continuous g := by
    dsimp [g, grand]
    refine Continuous.sub (Continuous.add ?_ ?_) (continuous_const.mul (hcont_exp _))
    · refine continuous_const.mul (Continuous.sub (hcont_exp _) ?_)
      exact continuous_finsetSum _ fun x _ => continuous_const.mul (hcont_exp _)
    · exact continuous_const.mul (continuous_norm.pow 2)
  have hcomp : IsCompact (Metric.sphere (0 : Vec d L) 1) := isCompact_sphere 0 1
  let e₀ : Vec d L := EuclideanSpace.single ∅ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : Vec d L => v ∅) h0
    simp [e₀] at this
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
  let u₀ : Vec d L := ((‖e₀‖⁻¹ : ℝ) : ℂ) • e₀
  have hu₀ : u₀ ∈ Metric.sphere (0 : Vec d L) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [u₀]
    rw [norm_smul]
    simp [he₀_pos.ne']
  obtain ⟨φ, hφ_sp, hmin⟩ := hcomp.exists_isMinOn ⟨u₀, hu₀⟩ hcont.continuousOn
  have hφ1 : ‖φ‖ = 1 := mem_sphere_zero_iff_norm.mp hφ_sp
  have hV_pos : 0 < volume d U L := by
    have hR := polaronR_pos d hU
    have hN : 0 < (torusSites d L : ℝ) := by
      have := NeZero.pos L
      unfold torusSites; positivity
    unfold volume; positivity
  let p : ℝ := -(g φ) / volume d U L
  have hp_eq : -p * volume d U L = g φ := by
    dsimp [p]
    rw [neg_div, neg_neg, div_mul_cancel₀ _ hV_pos.ne']
  refine ⟨p, ?_, φ, hφ1, hp_eq.symm⟩
  unfold Lowest
  rw [hp_eq]
  refine ⟨⟨φ, hφ1, rfl⟩, ?_⟩
  rintro r ⟨ψ, hψ1, rfl⟩
  exact hmin (mem_sphere_zero_iff_norm.mpr hψ1)


end Witnesses

/-- Boundary estimate for the product shift used by the low joining law. -/
theorem boundary_estimate {d : Dim} {L q : ℕ} [NeZero L] {M : ℝ}
    (hq : 0 < q) (hL : q ∣ L) (P : Law (Draw d q)) (hP : ProductLaw (d := d) P M)
    (O : Region d L) (ho : UnionGrid (d := d) q O) (r : ℕ) (x : V d L) :
    P.mean (fun t => let A := shift (d := d) O t
      if x ∈ thicken d (r:ℝ) (rim d A ∪ rim d Aᶜ) then (1:ℝ) else 0) ≤
        3 * (d.toNat:ℝ) * M * ((r:ℝ)+1) / q := by
  obtain ⟨w,hw,ht,he⟩ := hP
  have hw' : CellSurface.ShiftWeights d.toNat q M w :=
    ⟨fun j i => (hw j i).1, ht, fun j i => (hw j i).2⟩
  have h := prob_near_boundary_le (d := d) hq hL hw' ho r x
  rw [regionLaw_mean] at h
  unfold Law.mean
  simp_rw [he]
  exact h

end Low
end ExactHubbard
