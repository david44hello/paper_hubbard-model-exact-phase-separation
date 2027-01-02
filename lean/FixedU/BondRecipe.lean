-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BRecPoly
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace ComplexConjugate
open HubbardCoexistence.Phys
namespace BeforeCut

section LatticeShapes
variable {d : Dim}

lemma unitOffset_ne_zero (i : Fin d.toNat) : (unitOffset i : Offset d) ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [unitOffset] at hi

lemma lattice_adj_zero_unit (i : Fin d.toNat) :
    (ADHH.lattice d.toNat).Adj 0 (unitOffset i) := by
  refine ⟨(unitOffset_ne_zero i).symm, i, Or.inl ?_⟩
  simp [unitOffset]

lemma lattice_adj_zero_neg_unit (i : Fin d.toNat) :
    (ADHH.lattice d.toNat).Adj 0 (-unitOffset i) := by
  refine ⟨?_, i, Or.inr ?_⟩
  · intro h
    have hi := congrFun h.symm i
    simp [unitOffset] at hi
  · simp [unitOffset]

lemma lattice_adj_add_unit (c : Offset d) (j : Fin d.toNat) :
    (ADHH.lattice d.toNat).Adj c (c + unitOffset j) := by
  refine ⟨?_, j, Or.inl rfl⟩
  intro h
  have hj := congrFun h j
  simp [unitOffset] at hj

lemma lattice_adj_sub_unit (c : Offset d) (j : Fin d.toNat) :
    (ADHH.lattice d.toNat).Adj c (c - unitOffset j) := by
  refine ⟨?_, j, Or.inr ?_⟩
  · intro h
    have hj := congrFun h j
    simp only [Pi.sub_apply, unitOffset, Pi.single_eq_same] at hj
    omega
  · simp [unitOffset]

lemma induce_connected_of_center {T : Finset (Offset d)} {c : Offset d} (hc : c ∈ T)
    (hadj : ∀ z ∈ T, z = c ∨ (ADHH.lattice d.toNat).Adj c z) :
    ((ADHH.lattice d.toNat).induce (T : Set (Offset d))).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨c, hc⟩, ?_⟩
  intro ⟨z, hz⟩
  rcases hadj z hz with rfl | hcz
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable hcz

lemma bondSites_card_and_connected (i : Fin d.toNat) :
    (bondSites (d := d) i).card = 2 ∧
      ((ADHH.lattice d.toNat).induce (bondSites (d := d) i : Set (Offset d))).Connected := by
  have hadj := lattice_adj_zero_unit (d := d) i
  refine ⟨by rw [bondSites, Finset.card_pair hadj.ne], ?_⟩
  apply induce_connected_of_center (c := 0) (by simp [bondSites])
  intro z hz
  rcases (by simpa [bondSites] using hz : z = 0 ∨ z = unitOffset i) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr hadj

lemma star3_card_and_connected {T : Finset (Offset d)} {c u v : Offset d}
    (hT : T = {c, u, v})
    (hcu : (ADHH.lattice d.toNat).Adj c u)
    (hcv : (ADHH.lattice d.toNat).Adj c v)
    (huv : u ≠ v) :
    T.card = 3 ∧ ((ADHH.lattice d.toNat).induce (T : Set (Offset d))).Connected := by
  have hc_not : c ∉ ({u, v} : Finset (Offset d)) := by
    simp [hcu.ne, hcv.ne]
  refine ⟨by rw [hT, Finset.card_insert_of_notMem hc_not, Finset.card_pair huv], ?_⟩
  apply induce_connected_of_center (c := c) (by simp [hT])
  intro z hz
  rcases (by simpa [hT] using hz : z = c ∨ z = u ∨ z = v) with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr hcu
  · exact Or.inr hcv

def shiftSites (a : Offset d) (T : Finset (Offset d)) : Finset (Offset d) :=
  T.image fun b => a + b

def pairSites (i j : Fin d.toNat) (a : Offset d) : Finset (Offset d) :=
  bondSites i ∪ shiftSites a (bondSites j)

lemma shiftSites_bondSites (a : Offset d) (j : Fin d.toNat) :
    shiftSites a (bondSites j) = {a, a + unitOffset j} := by
  ext z
  simp [shiftSites, bondSites]

def shifts (i j : Fin d.toNat) : List (Offset d) :=
  if i = j then
    [-unitOffset j, unitOffset i]
  else
    [0, -unitOffset j, unitOffset i, unitOffset i - unitOffset j]

lemma shifts_nodup (i j : Fin d.toNat) : (shifts (d := d) i j).Nodup := by
  unfold shifts
  split_ifs with hij
  · subst hij
    rw [List.nodup_cons, List.mem_singleton]
    refine ⟨?_, List.nodup_singleton _⟩
    intro h
    have hi := congrFun h i
    simp [unitOffset] at hi
  · have h01 : (0 : Offset d) ≠ -unitOffset j := by
      intro h; have hj := congrFun h j; simp [unitOffset] at hj
    have h02 : (0 : Offset d) ≠ unitOffset i := (unitOffset_ne_zero i).symm
    have h03 : (0 : Offset d) ≠ unitOffset i - unitOffset j := by
      intro h; have hi := congrFun h i; simp [unitOffset, hij] at hi
    have h12 : (-unitOffset j : Offset d) ≠ unitOffset i := by
      intro h; have hi := congrFun h i; simp [unitOffset, hij] at hi
    have h13 : (-unitOffset j : Offset d) ≠ unitOffset i - unitOffset j := by
      intro h; have hi := congrFun h i; simp [unitOffset, hij] at hi
    have h23 : (unitOffset i : Offset d) ≠ unitOffset i - unitOffset j := by
      intro h; have hj := congrFun h j; simp [unitOffset, hij] at hj
    simp [h01, h02, h03, h12, h13, h23]

lemma shifts_coord_abs_le (i j : Fin d.toNat) {a : Offset d}
    (ha : a ∈ shifts (d := d) i j) (k : Fin d.toNat) : |a k| ≤ 1 := by
  unfold shifts at ha
  split_ifs at ha with hij
  · simp at ha
    rcases ha with rfl | rfl
    · by_cases hk : k = j <;> simp [unitOffset, hk]
    · by_cases hk : k = i <;> simp [unitOffset, hk]
  · simp at ha
    rcases ha with rfl | rfl | rfl | rfl
    · simp
    · by_cases hk : k = j <;> simp [unitOffset, hk]
    · by_cases hk : k = i <;> simp [unitOffset, hk]
    · by_cases hki : k = i
      · subst hki; simp [unitOffset, hij]
      · by_cases hkj : k = j
        · subst hkj; simp [unitOffset, Ne.symm hij]
        · simp [unitOffset, hki, hkj]

lemma pairSites_card_and_connected (i j : Fin d.toNat) {a : Offset d}
    (ha : a ∈ shifts (d := d) i j) :
    (pairSites i j a).card = 3 ∧
      ((ADHH.lattice d.toNat).induce (pairSites i j a : Set (Offset d))).Connected := by
  unfold shifts at ha
  split_ifs at ha with hij
  · simp at ha
    rcases ha with rfl | rfl
    · refine star3_card_and_connected (c := 0) (u := unitOffset i) (v := -unitOffset j)
        ?_ (lattice_adj_zero_unit i) (lattice_adj_zero_neg_unit j) ?_
      · rw [pairSites, shiftSites_bondSites, bondSites]; ext z; simp; tauto
      · intro h; subst hij; have hi := congrFun h i; simp [unitOffset] at hi
    · refine star3_card_and_connected (c := unitOffset i) (u := 0)
        (v := unitOffset i + unitOffset j) ?_
        (lattice_adj_zero_unit i).symm (lattice_adj_add_unit (unitOffset i) j) ?_
      · rw [pairSites, shiftSites_bondSites, bondSites]; ext z; simp; tauto
      · intro h; subst hij; have hi := congrFun h i; simp [unitOffset] at hi
  · simp at ha
    rcases ha with rfl | rfl | rfl | rfl
    · refine star3_card_and_connected (c := 0) (u := unitOffset i) (v := unitOffset j)
        ?_ (lattice_adj_zero_unit i) (lattice_adj_zero_unit j) ?_
      · rw [pairSites, shiftSites_bondSites, bondSites]; ext z; simp
      · intro h; have hi := congrFun h i; simp [unitOffset, hij] at hi
    · refine star3_card_and_connected (c := 0) (u := unitOffset i) (v := -unitOffset j)
        ?_ (lattice_adj_zero_unit i) (lattice_adj_zero_neg_unit j) ?_
      · rw [pairSites, shiftSites_bondSites, bondSites]; ext z; simp; tauto
      · intro h; have hi := congrFun h i; simp [unitOffset, hij] at hi
    · refine star3_card_and_connected (c := unitOffset i) (u := 0)
        (v := unitOffset i + unitOffset j) ?_
        (lattice_adj_zero_unit i).symm (lattice_adj_add_unit (unitOffset i) j) ?_
      · rw [pairSites, shiftSites_bondSites, bondSites]; ext z; simp; tauto
      · intro h; have hi := congrFun h i; simp [unitOffset, hij] at hi
    · refine star3_card_and_connected (c := unitOffset i) (u := 0)
        (v := unitOffset i - unitOffset j) ?_
        (lattice_adj_zero_unit i).symm (lattice_adj_sub_unit (unitOffset i) j) ?_
      · rw [pairSites, shiftSites_bondSites, bondSites, sub_add_cancel]; ext z; simp; tauto
      · intro h; have hi := congrFun h i; simp [unitOffset, hij] at hi

def liftLeft (i j : Fin d.toNat) (a : Offset d) : ↥(bondSites i) → ↥(pairSites i j a) :=
  fun b => ⟨b.val, Finset.mem_union_left _ b.property⟩

def liftRight (i j : Fin d.toNat) (a : Offset d) : ↥(bondSites j) → ↥(pairSites i j a) :=
  fun b => ⟨a + b.val, Finset.mem_union_right _ (Finset.mem_image_of_mem _ b.property)⟩

def pSecond3 (U : ℝ) (i j : Fin d.toNat) (a : Offset d) :
    PolynomialOn d (pairSites i j a) :=
  pSmul ((U⁻¹ : ℝ) : ℂ)
    (pComm (pMap (liftLeft i j a) (pPlus i)) (pMap (liftRight i j a) (pMinus j)))

def shape2 (U : ℝ) (i : Fin d.toNat) : Shape d :=
  ⟨bondSites i, pSecond2 U i⟩

def shape3 (U : ℝ) (i j : Fin d.toNat) (a : Offset d) : Shape d :=
  ⟨pairSites i j a, pSecond3 U i j a⟩

def concatRecipes : List (Recipe d) → Recipe d
  | [] => []
  | r :: rs => r ++ concatRecipes rs

lemma mem_concatRecipes {sh : Shape d} {rs : List (Recipe d)} :
    sh ∈ concatRecipes rs ↔ ∃ r ∈ rs, sh ∈ r := by
  induction rs with
  | nil => simp [concatRecipes]
  | cons r rs ih =>
    simp only [concatRecipes, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨r', hr', h⟩)
      · exact ⟨r, Or.inl rfl, h⟩
      · exact ⟨r', Or.inr hr', h⟩
    · rintro ⟨r', rfl | hr', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨r', hr', h⟩

def recipe2 (d : Dim) (U : ℝ) : Recipe d :=
  (List.finRange d.toNat).map (shape2 U)

def recipe3Pair (U : ℝ) (i j : Fin d.toNat) : Recipe d :=
  (shifts i j).map (shape3 U i j)

def recipe3 (d : Dim) (U : ℝ) : Recipe d :=
  concatRecipes ((List.finRange d.toNat).map fun i =>
    concatRecipes ((List.finRange d.toNat).map fun j => recipe3Pair U i j))

def bondSeries (d : Dim) (U : ℝ) : Series d
  | 2 => recipe2 d U
  | 3 => recipe3 d U
  | _ => []

theorem bondSeries_shapes (d : Dim) (U : ℝ) : Shapes (bondSeries d U) := by
  intro n sh hsh
  match n with
  | 0 => simp [bondSeries] at hsh
  | 1 => simp [bondSeries] at hsh
  | 2 =>
    simp only [bondSeries, recipe2, List.mem_map] at hsh
    obtain ⟨i, _, rfl⟩ := hsh
    exact bondSites_card_and_connected i
  | 3 =>
    simp only [bondSeries, recipe3, mem_concatRecipes, List.mem_map] at hsh
    obtain ⟨_, ⟨i, _, rfl⟩, hsh⟩ := hsh
    simp only [mem_concatRecipes, List.mem_map] at hsh
    obtain ⟨_, ⟨j, _, rfl⟩, hsh⟩ := hsh
    simp only [recipe3Pair, List.mem_map] at hsh
    obtain ⟨a, ha, rfl⟩ := hsh
    exact pairSites_card_and_connected i j ha
  | n + 4 => simp [bondSeries] at hsh

end LatticeShapes

section TorusCombinatorics
variable {d : Dim} {L : ℕ}

private lemma zmod_intCast_ne_zero {k : ℤ} (hk0 : k ≠ 0) (hkL : |k| < (L : ℤ)) :
    (k : ZMod L) ≠ 0 := by
  intro h
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd k L).mp h
  exact hk0 (Int.eq_zero_of_abs_lt_dvd hdvd hkL)

private lemma one_ne_zero_zmod (hL : 2 < L) : (1 : ZMod L) ≠ 0 := by
  have h := zmod_intCast_ne_zero (L := L) (k := 1) (by omega)
    (by simpa using (by exact_mod_cast (by omega : 1 < L) : (1 : ℤ) < L))
  simpa using h

private lemma two_ne_zero_zmod (hL : 2 < L) : (2 : ZMod L) ≠ 0 := by
  have h := zmod_intCast_ne_zero (L := L) (k := 2) (by omega)
    (by simpa using (by exact_mod_cast hL : (2 : ℤ) < L))
  simpa using h

lemma torusBond_card (hL : 1 < L) (i : Fin d.toNat) (x : V d L) :
    (torusBond (d := d) i x).card = 2 :=
  Finset.card_pair (torusBond_adj hL i x).ne

lemma torusBond_inj (hL : 2 < L) {i j : Fin d.toNat} {x y : V d L}
    (heq : torusBond (d := d) i x = torusBond (d := d) j y) : i = j ∧ x = y := by
  have h10 := one_ne_zero_zmod (L := L) hL
  have h20 := two_ne_zero_zmod (L := L) hL
  have hy : y ∈ torusBond (d := d) i x := by
    rw [heq]; simp [torusBond]
  have hy' : y + Pi.single j 1 ∈ torusBond (d := d) i x := by
    rw [heq]; simp [torusBond]
  simp only [torusBond, Finset.mem_insert, Finset.mem_singleton] at hy hy'
  rcases hy with hy1 | hy2 <;> rcases hy' with h' | h'
  · exfalso
    rw [hy1] at h'
    have hj := congrFun h' j
    simp only [Pi.add_apply, Pi.single_eq_same] at hj
    exact h10 (by linear_combination hj)
  · refine ⟨?_, hy1.symm⟩
    rw [hy1] at h'
    by_contra hij
    have hi := congrFun h' i
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
    exact h10 (by linear_combination -hi)
  · exfalso
    rw [hy2] at h'
    by_cases hij : i = j
    · subst hij
      have hi := congrFun h' i
      simp only [Pi.add_apply, Pi.single_eq_same] at hi
      exact h20 (by linear_combination hi)
    · have hi := congrFun h' i
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at hi
      exact h10 (by linear_combination hi)
  · exfalso
    rw [← hy2] at h'
    have hj := congrFun h' j
    simp only [Pi.add_apply, Pi.single_eq_same] at hj
    exact h10 (by linear_combination hj)

lemma exists_torusBond_of_adj {u v : V d L} {S : SetOfSites d L}
    (hadj : (torusGraph d.toNat L).Adj u v) (hS : ({u, v} : SetOfSites d L) = S) :
    ∃ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x = S := by
  obtain ⟨_, i, h | h⟩ := hadj
  · exact ⟨i, u, by simpa [torusBond, h] using hS⟩
  · exact ⟨i, v, by rw [← hS, h, Finset.pair_comm]; rfl⟩

lemma not_torusBond_of_card_ne_two (hL : 1 < L) {S : SetOfSites d L} (hS : S.card ≠ 2) :
    ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S := by
  intro i x hix
  apply hS
  rw [← hix, torusBond_card hL]

private lemma list_sum_toFinset_of_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hl : l.Nodup) (g : α → M) :
    (l.map g).sum = ∑ y ∈ l.toFinset, g y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hna, hnd⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hna), ih hnd]

private lemma list_sum_eq_univ_sum {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hl : l.Nodup) (g : α → M) (hsupp : ∀ y, y ∉ l → g y = 0) :
    (l.map g).sum = ∑ y : α, g y := by
  rw [list_sum_toFinset_of_nodup l hl g]
  exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy =>
    hsupp y (by simpa using hy)

private lemma list_sum_finset_sum_comm {α β M : Type*} [AddCommMonoid M]
    (l : List α) (s : Finset β) (f : α → β → M) :
    (l.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (l.map fun a => f a b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

end TorusCombinatorics

section TorusAgreement
variable {d : Dim} {L : ℕ} [NeZero L]

lemma vZeroTerm_eq_zero_of_not_torusBond {S : SetOfSites d L}
    (h : ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S) :
    vZeroTerm (d := d) S = 0 := by
  unfold vZeroTerm
  suffices hsum : (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        bondHopD x y else 0) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  refine ite_eq_right fun ⟨hadj, hS⟩ => ?_
  obtain ⟨i, x, hix⟩ := exists_torusBond_of_adj hadj hS
  exact h i x hix

lemma hops_eq_zero_of_not_torusBond {S : SetOfSites d L}
    (h : ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S) :
    hops (d := d) S = 0 := by
  unfold hops
  suffices hsum : (∑ x ∈ S, ∑ y ∈ S,
      if (torusGraph d.toNat L).Adj x y ∧ ({x, y} : SetOfSites d L) = S then
        -∑ σ : Fin 2, (create (x, σ) * annihilate (y, σ) + create (y, σ) * annihilate (x, σ))
      else 0) = 0 by
    rw [hsum, smul_zero]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  refine ite_eq_right fun ⟨hadj, hS⟩ => ?_
  obtain ⟨i, x, hix⟩ := exists_torusBond_of_adj hadj hS
  exact h i x hix

lemma plus_eq_zero_of_not_torusBond {S : SetOfSites d L}
    (h : ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S) :
    plus (d := d) S = 0 := by
  simp [plus, hops_eq_zero_of_not_torusBond h]

lemma minus_eq_zero_of_not_torusBond {S : SetOfSites d L}
    (h : ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S) :
    minus (d := d) S = 0 := by
  simp [minus, plus_eq_zero_of_not_torusBond h]

lemma second_lt_two (hL : 1 < L) (U : ℝ) {S : SetOfSites d L} (hS : S.card < 2) :
    second d L U S = 0 := by
  have hv : vZeroTerm (d := d) S = 0 :=
    vZeroTerm_eq_zero_of_not_torusBond (not_torusBond_of_card_ne_two hL (by omega))
  have hb : bracket (d := d) plus minus S = 0 := by
    refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun F _ => ?_
    split
    · rename_i hTF
      have hTc : T.card ≠ 2 := by
        intro h2
        have hle : T.card ≤ S.card := by
          rw [← hTF.1]
          exact Finset.card_le_card Finset.subset_union_left
        omega
      simp [plus_eq_zero_of_not_torusBond (not_torusBond_of_card_ne_two hL hTc)]
    · rfl
  rw [second, Pi.add_apply, Pi.smul_apply, hv, hb, smul_zero, add_zero]

lemma bracket_card_two (hL : 1 < L) {S : SetOfSites d L} (hS : S.card = 2) :
    bracket (d := d) plus minus S =
      plus (d := d) S * minus (d := d) S - minus (d := d) S * plus (d := d) S := by
  unfold bracket
  rw [Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single S]
    · have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [Finset.union_idempotent, Finset.inter_self, ite_eq_left ⟨rfl, hne⟩]
    · intro F _ hFS
      split
      · rename_i hSF
        by_cases hFc : F.card = 2
        · exfalso
          apply hFS
          exact Finset.eq_of_subset_of_card_le
            (by rw [← hSF.1]; exact Finset.subset_union_right) (by omega)
        · simp [minus_eq_zero_of_not_torusBond (not_torusBond_of_card_ne_two hL hFc)]
      · rfl
    · exact fun h => absurd (Finset.mem_univ S) h
  · intro T _ hTS
    refine Finset.sum_eq_zero fun F _ => ?_
    split
    · rename_i hTF
      by_cases hTc : T.card = 2
      · exfalso
        apply hTS
        exact Finset.eq_of_subset_of_card_le
          (by rw [← hTF.1]; exact Finset.subset_union_left) (by omega)
      · simp [plus_eq_zero_of_not_torusBond (not_torusBond_of_card_ne_two hL hTc)]
    · rfl
  · exact fun h => absurd (Finset.mem_univ S) h

lemma second_card_two (hL : 2 < L) (U : ℝ) {S : SetOfSites d L} (hS : S.card = 2) :
    second d L U S = localTerm (recipe2 d U) S := by
  have hL1 : 1 < L := by omega
  have hlt : localTerm (recipe2 d U) S =
      ∑ i : Fin d.toNat, ∑ x : V d L,
        if torusBond (d := d) i x = S then realize (d := d) x (pSecond2 U i) else 0 := by
    unfold localTerm recipe2
    rw [List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    simp [shape2, image_place_bondSites]
  rw [hlt]
  by_cases hex : ∃ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x = S
  · obtain ⟨i₀, x₀, hix₀⟩ := hex
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single x₀]
      · rw [ite_eq_left hix₀, realize_pSecond2 hL1, hix₀, second, Pi.add_apply,
          Pi.smul_apply, bracket_card_two hL1 hS]
      · intro x _ hx
        refine ite_eq_right fun h => hx ?_
        exact (torusBond_inj hL (h.trans hix₀.symm)).2
      · exact fun h => absurd (Finset.mem_univ x₀) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => hi ?_
      exact (torusBond_inj hL (h.trans hix₀.symm)).1
    · exact fun h => absurd (Finset.mem_univ i₀) h
  · have hex' : ∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ S :=
      fun i x h => hex ⟨i, x, h⟩
    have hrhs : (∑ i : Fin d.toNat, ∑ x : V d L,
        if torusBond (d := d) i x = S then realize (d := d) x (pSecond2 U i) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ite_eq_right (hex' i x)
    rw [hrhs, second, Pi.add_apply, Pi.smul_apply, bracket_card_two hL1 hS,
      vZeroTerm_eq_zero_of_not_torusBond hex', plus_eq_zero_of_not_torusBond hex',
      minus_eq_zero_of_not_torusBond hex']
    simp

lemma image_place_shiftSites (a : Offset d) (T : Finset (Offset d)) (x : V d L) :
    (shiftSites a T).image (place (d := d) x) =
      T.image (place (d := d) (place (d := d) x a)) := by
  unfold shiftSites
  rw [Finset.image_image]
  refine Finset.image_congr fun b _ => place_add x a b

lemma image_place_pairSites (i j : Fin d.toNat) (a : Offset d) (x : V d L) :
    (pairSites i j a).image (place (d := d) x) =
      torusBond (d := d) i x ∪ torusBond (d := d) j (place (d := d) x a) := by
  unfold pairSites
  rw [Finset.image_union, image_place_bondSites, image_place_shiftSites, image_place_bondSites]

lemma realize_pSecond3 (hL : 1 < L) (U : ℝ) (i j : Fin d.toNat) (a : Offset d) (x : V d L) :
    realize (d := d) x (pSecond3 U i j a) =
      ((U⁻¹ : ℝ) : ℂ) •
        (plus (d := d) (torusBond i x) * minus (d := d) (torusBond j (place (d := d) x a)) -
          minus (d := d) (torusBond j (place (d := d) x a)) * plus (d := d) (torusBond i x)) := by
  rw [pSecond3, realize_pSmul, realize_pComm,
    realize_pMap_incl x (liftLeft i j a) (fun _ => rfl),
    realize_pMap_shift x a (liftRight i j a) (fun _ => rfl),
    realize_pPlus hL, realize_pMinus hL]

lemma localTerm_concatRecipes (rs : List (Recipe d)) (S : SetOfSites d L) :
    localTerm (concatRecipes rs) S = (rs.map fun r => localTerm r S).sum := by
  induction rs with
  | nil => simp [concatRecipes, localTerm]
  | cons r rs ih =>
    simp only [concatRecipes, append_eq, ih, List.map_cons, List.sum_cons]

private lemma place_neg_unitOffset (x : V d L) (j : Fin d.toNat) :
    place (d := d) x (-unitOffset j) = x - Pi.single j 1 := by
  funext k
  by_cases h : k = j
  · subst h; simp [place, unitOffset, sub_eq_add_neg]
  · simp [place, unitOffset, h]

private lemma place_sub_unitOffset (x : V d L) (i j : Fin d.toNat) :
    place (d := d) x (unitOffset i - unitOffset j) =
      x + Pi.single i 1 - Pi.single j 1 := by
  funext k
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; simp [place, unitOffset]
    · simp [place, unitOffset, hkj]
  · by_cases hkj : k = j
    · subst hkj; simp [place, unitOffset, hki, sub_eq_add_neg]
    · simp [place, unitOffset, hki, hkj]

lemma torusBond_inter_nonempty_of_mem_shifts (i j : Fin d.toNat) (x : V d L)
    {a : Offset d} (ha : a ∈ shifts (d := d) i j) :
    (torusBond (d := d) i x ∩ torusBond (d := d) j (place (d := d) x a)).Nonempty := by
  have hcases : a = 0 ∨ a = -unitOffset j ∨ a = unitOffset i ∨
      a = unitOffset i - unitOffset j := by
    unfold shifts at ha
    split_ifs at ha <;> simp at ha <;> tauto
  rcases hcases with rfl | rfl | rfl | rfl
  · exact ⟨x, Finset.mem_inter.mpr ⟨by simp [torusBond], by simp [torusBond, place_zero]⟩⟩
  · refine ⟨x, Finset.mem_inter.mpr ⟨by simp [torusBond], ?_⟩⟩
    simp [torusBond, place_neg_unitOffset]
  · refine ⟨x + Pi.single i 1, Finset.mem_inter.mpr ⟨by simp [torusBond], ?_⟩⟩
    simp [torusBond, place_unitOffset]
  · refine ⟨x + Pi.single i 1, Finset.mem_inter.mpr ⟨by simp [torusBond], ?_⟩⟩
    simp [torusBond, place_sub_unitOffset]

lemma mem_map_place_shifts_of_card_three {i j : Fin d.toNat} {x y : V d L}
    {S : SetOfSites d L} (hS : S.card = 3)
    (hu : torusBond (d := d) i x ∪ torusBond (d := d) j y = S)
    (hne : (torusBond (d := d) i x ∩ torusBond (d := d) j y).Nonempty) :
    y ∈ (shifts (d := d) i j).map (place (d := d) x) := by
  have hnot_same : ¬(i = j ∧ y = x) := by
    rintro ⟨hi, hy⟩
    rw [hi, hy, Finset.union_idempotent] at hu
    have hle : (torusBond (d := d) j x).card ≤ 2 := bond_card rfl
    rw [hu] at hle
    omega
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
  simp only [torusBond, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
  · have hyx : y = x := h2.symm.trans h1
    have hij : i ≠ j := fun h => hnot_same ⟨h, hyx⟩
    rw [List.mem_map]
    exact ⟨0, by simp [shifts, hij], by rw [place_zero, hyx]⟩
  · have hy : y = x - Pi.single j 1 := eq_sub_of_add_eq (h2.symm.trans h1)
    rw [List.mem_map]
    refine ⟨-unitOffset j, ?_, by rw [place_neg_unitOffset, hy]⟩
    unfold shifts; split_ifs <;> simp
  · have hy : y = x + Pi.single i 1 := h2.symm.trans h1
    rw [List.mem_map]
    refine ⟨unitOffset i, ?_, by rw [place_unitOffset, hy]⟩
    unfold shifts; split_ifs <;> simp
  · have hy : y = x + Pi.single i 1 - Pi.single j 1 := eq_sub_of_add_eq (h2.symm.trans h1)
    have hij : i ≠ j := by
      intro h
      subst h
      exact hnot_same ⟨rfl, by simpa using hy⟩
    rw [List.mem_map]
    exact ⟨unitOffset i - unitOffset j, by simp [shifts, hij],
      by rw [place_sub_unitOffset, hy]⟩

lemma map_place_shifts_nodup (hL : 2 < L) (i j : Fin d.toNat) (x : V d L) :
    ((shifts (d := d) i j).map (place (d := d) x)).Nodup := by
  refine (shifts_nodup (d := d) i j).map_on ?_
  intro a ha b hb heq
  funext k
  have hk := congrFun heq k
  simp only [place] at hk
  have h0 : ((a k - b k : ℤ) : ZMod L) = 0 := by push_cast; linear_combination hk
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have ha1 := shifts_coord_abs_le i j ha k
  have hb1 := shifts_coord_abs_le i j hb k
  have habs : |a k - b k| < (L : ℤ) := by
    have h2 : (2 : ℤ) < (L : ℤ) := by exact_mod_cast hL
    have htri : |a k - b k| ≤ |a k| + |b k| := abs_sub (a k) (b k)
    omega
  have hz := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

private lemma sum_torusBond_eq_sum_sets {M : Type*} [AddCommMonoid M]
    (hL : 2 < L) (H : SetOfSites d L → M)
    (hzero : ∀ T : SetOfSites d L,
      (∀ (i : Fin d.toNat) (x : V d L), torusBond (d := d) i x ≠ T) → H T = 0) :
    (∑ i : Fin d.toNat, ∑ x : V d L, H (torusBond (d := d) i x)) =
      ∑ T : SetOfSites d L, H T := by
  let Φ : Fin d.toNat × V d L → SetOfSites d L := fun p => torusBond (d := d) p.1 p.2
  let univP : Finset (Fin d.toNat × V d L) := Finset.univ
  have hinj : Set.InjOn Φ (univP : Set (Fin d.toNat × V d L)) := by
    intro p₁ _ p₂ _ heq
    obtain ⟨hi, hx⟩ := torusBond_inj hL heq
    exact Prod.ext hi hx
  rw [← Fintype.sum_prod_type', ← Finset.sum_image hinj]
  refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT => hzero T ?_
  intro i x hix
  exact hT (Finset.mem_image.mpr ⟨(i, x), Finset.mem_univ _, hix⟩)

def pairBracketTerm (U : ℝ) (T F : SetOfSites d L) : Op d L :=
  ((U⁻¹ : ℝ) : ℂ) •
    (plus (d := d) T * minus (d := d) F - minus (d := d) F * plus (d := d) T)

lemma localTerm_recipe3Pair (hL : 2 < L) (U : ℝ) {S : SetOfSites d L} (hS : S.card = 3)
    (i j : Fin d.toNat) :
    localTerm (recipe3Pair (d := d) U i j) S =
      ∑ x : V d L, ∑ y : V d L,
        if torusBond (d := d) i x ∪ torusBond (d := d) j y = S ∧
            (torusBond (d := d) i x ∩ torusBond (d := d) j y).Nonempty then
          pairBracketTerm U (torusBond (d := d) i x) (torusBond (d := d) j y)
        else 0 := by
  have hL1 : 1 < L := by omega
  unfold localTerm recipe3Pair
  rw [List.map_map, Function.comp_def, list_sum_finset_sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  let g : V d L → Op d L := fun y =>
    if torusBond (d := d) i x ∪ torusBond (d := d) j y = S ∧
        (torusBond (d := d) i x ∩ torusBond (d := d) j y).Nonempty then
      pairBracketTerm U (torusBond (d := d) i x) (torusBond (d := d) j y)
    else 0
  have hmap : ((shifts (d := d) i j).map fun a =>
      if (shape3 U i j a).sites.image (place (d := d) x) = S then
        realize (d := d) x (shape3 U i j a).words else 0) =
      (((shifts (d := d) i j).map (place (d := d) x)).map g) := by
    rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp_apply, shape3, g, image_place_pairSites, realize_pSecond3 hL1]
    change (if torusBond (d := d) i x ∪ torusBond (d := d) j (place (d := d) x a) = S then
        pairBracketTerm U (torusBond (d := d) i x) (torusBond (d := d) j (place (d := d) x a))
      else 0) = _
    have hne := torusBond_inter_nonempty_of_mem_shifts i j x ha
    by_cases hu : torusBond (d := d) i x ∪ torusBond (d := d) j (place (d := d) x a) = S
    · rw [ite_eq_left hu, ite_eq_left ⟨hu, hne⟩]
    · rw [ite_eq_right hu, ite_eq_right (fun h => hu h.1)]
  rw [hmap]
  refine list_sum_eq_univ_sum _ (map_place_shifts_nodup hL i j x) g fun y hy => ?_
  dsimp only [g]
  refine ite_eq_right fun ⟨hu, hne⟩ => hy ?_
  exact mem_map_place_shifts_of_card_three hS hu hne

lemma second_card_three (hL : 2 < L) (U : ℝ) {S : SetOfSites d L} (hS : S.card = 3) :
    second d L U S = localTerm (recipe3 d U) S := by
  have hv0 : vZeroTerm (d := d) S = 0 := (zero_large (by omega : 2 < S.card)).1
  have hrec3 : localTerm (recipe3 d U) S =
      ∑ i : Fin d.toNat, ∑ j : Fin d.toNat, localTerm (recipe3Pair (d := d) U i j) S := by
    unfold recipe3
    rw [localTerm_concatRecipes, List.map_map, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    rw [localTerm_concatRecipes, List.map_map, ← Fin.sum_univ_def]
    rfl
  rw [hrec3]
  simp_rw [localTerm_recipe3Pair hL U hS]
  have hswap : (∑ i : Fin d.toNat, ∑ j : Fin d.toNat, ∑ x : V d L, ∑ y : V d L,
      if torusBond (d := d) i x ∪ torusBond (d := d) j y = S ∧
          (torusBond (d := d) i x ∩ torusBond (d := d) j y).Nonempty then
        pairBracketTerm U (torusBond (d := d) i x) (torusBond (d := d) j y) else 0) =
      ∑ i : Fin d.toNat, ∑ x : V d L, ∑ j : Fin d.toNat, ∑ y : V d L,
        if torusBond (d := d) i x ∪ torusBond (d := d) j y = S ∧
            (torusBond (d := d) i x ∩ torusBond (d := d) j y).Nonempty then
          pairBracketTerm U (torusBond (d := d) i x) (torusBond (d := d) j y) else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hinner (T : SetOfSites d L) :
      (∑ j : Fin d.toNat, ∑ y : V d L,
        if T ∪ torusBond (d := d) j y = S ∧ (T ∩ torusBond (d := d) j y).Nonempty then
          pairBracketTerm U T (torusBond (d := d) j y) else 0) =
      ∑ F : SetOfSites d L,
        if T ∪ F = S ∧ (T ∩ F).Nonempty then pairBracketTerm U T F else 0 := by
    refine sum_torusBond_eq_sum_sets hL
      (fun F => if T ∪ F = S ∧ (T ∩ F).Nonempty then pairBracketTerm U T F else 0)
      fun F hF => ?_
    split
    · simp [pairBracketTerm, minus_eq_zero_of_not_torusBond hF]
    · rfl
  simp_rw [hinner]
  have houter :
      (∑ i : Fin d.toNat, ∑ x : V d L, ∑ F : SetOfSites d L,
        if torusBond (d := d) i x ∪ F = S ∧ (torusBond (d := d) i x ∩ F).Nonempty then
          pairBracketTerm U (torusBond (d := d) i x) F else 0) =
      ∑ T : SetOfSites d L, ∑ F : SetOfSites d L,
        if T ∪ F = S ∧ (T ∩ F).Nonempty then pairBracketTerm U T F else 0 := by
    refine sum_torusBond_eq_sum_sets hL
      (fun T => ∑ F : SetOfSites d L,
        if T ∪ F = S ∧ (T ∩ F).Nonempty then pairBracketTerm U T F else 0)
      fun T hT => ?_
    refine Finset.sum_eq_zero fun F _ => ?_
    split
    · simp [pairBracketTerm, plus_eq_zero_of_not_torusBond hT]
    · rfl
  rw [houter, second, Pi.add_apply, hv0, zero_add, Pi.smul_apply]
  unfold bracket
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  split
  · rfl
  · exact smul_zero _

theorem bond_recipe (d : Dim) (U : ℝ) :
    ∃ Q : Series d, Shapes Q ∧
      ∀ L : ℕ, ∀ [NeZero L], 6 < L → IsEvenTorusSize L → Agrees Q (second d L U) := by
  refine ⟨bondSeries d U, bondSeries_shapes d U, ?_⟩
  intro L _ hL _ S _
  have hL1 : 1 < L := by omega
  have hL2 : 2 < L := by omega
  rcases (show S.card < 2 ∨ S.card = 2 ∨ S.card = 3 ∨ 3 < S.card by omega) with
    hlt2 | h2 | h3 | hgt3
  · have hEmpty : bondSeries d U S.card = [] := by
      rcases (show S.card = 0 ∨ S.card = 1 by omega) with h0 | h1
      · simp [h0, bondSeries]
      · simp [h1, bondSeries]
    rw [hEmpty, second_lt_two hL1 U hlt2]
    simp [localTerm]
  · rw [second_card_two hL2 U h2, h2]
    rfl
  · rw [second_card_three hL2 U h3, h3]
    rfl
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 4 := ⟨S.card - 4, by omega⟩
    rw [hk, show bondSeries d U (k + 4) = [] from rfl, second_large U hgt3]
    simp [localTerm]

end TorusAgreement

end BeforeCut

end FixedU
