-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.HBounds
public import WeakExchange.TileBox
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU

open HubbardCoexistence HubbardCoexistence.Phys WeakExchange
open scoped BigOperators

/-- Centered Hubbard ground energy on the open `L`-cube `[0, L)^d` with `n` electrons. -/
def openCubeHub (d L : ℕ) (U : ℝ) (n : ℕ) : ℝ :=
  eHub (regionGraph (latBox (0 : Fin d → ℤ) fun _ => L)) U n

/-- Removing periodic boundary edges between `(ℤ / Lℤ)^d` and `[0, L)^d` changes `eHub`
by at most `2 * blockSurface d L`, for any electron count `n ≤ 2 L^d`. -/
theorem abs_openCubeHub_sub_le (d L : ℕ) [NeZero L] (U : ℝ)
    {n : ℕ} (hn : n ≤ 2 * L ^ d) :
    |openCubeHub d L U n - eHub (torusGraph d L) U n| ≤ 2 * blockSurface d L := by
  classical
  set Q := latBox (0 : Fin d → ℤ) fun _ => L
  let e := ExDensity.cubeEquiv d L
  let K : SimpleGraph {x // x ∈ Q} := (torusGraph d L).comap e
  have hK : ∀ x y, K.Adj x y ↔ (torusGraph d L).Adj (e x) (e y) := fun _ _ => Iff.rfl
  let _ : DecidableRel K.Adj := fun x y => decidable_of_iff _ (hK x y).symm
  have hval : eHub K U n = eHub (torusGraph d L) U n :=
    eHub_congr e K (torusGraph d L) hK U n
  have hsub : ∀ x y, (regionGraph Q).Adj x y → K.Adj x y := by
    rintro x y hxy
    refine ⟨fun h => (regionGraph Q).ne_of_adj hxy (e.injective h), ?_⟩
    obtain ⟨j, hj | hj⟩ := hxy
    · exact ⟨j, Or.inl (ExDensity.cubeEquiv_add d L x y j hj)⟩
    · exact ⟨j, Or.inr (ExDensity.cubeEquiv_add d L y x j hj)⟩
  have hn' : n ≤ 2 * Fintype.card ↥Q := by
    rw [Fintype.card_congr e, card_site]
    exact hn
  unfold openCubeHub blockSurface
  rw [← hval]
  refine (abs_eHub_sub_le_delete_bonds (regionGraph Q) K hsub U hn').trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [ExDensity.latBoundary_eq, ← Finset.sum_coe_sort Q]
  refine Finset.sum_le_sum fun x _ => ?_
  refine ExDensity.sum_dir_le e e.injective _
    (fun j => e x + Pi.single j 1) (fun j => e x - Pi.single j 1)
    (fun j => x.1 + Pi.single j 1 ∉ Q) (fun j => x.1 - Pi.single j 1 ∉ Q) ?_
  rintro y ⟨⟨-, j, hstep | hstep⟩, hno⟩
  · refine ⟨j, Or.inl ⟨hstep, fun hmem => hno ?_⟩⟩
    have h1 : e ⟨_, hmem⟩ = e y :=
      (ExDensity.cubeEquiv_add d L x ⟨_, hmem⟩ j rfl).trans hstep.symm
    exact ⟨j, Or.inl (congrArg Subtype.val (e.injective h1)).symm⟩
  · refine ⟨j, Or.inr ⟨by rw [hstep, add_sub_cancel_right], fun hmem => hno ?_⟩⟩
    have h1 : e x = e ⟨_, hmem⟩ + Pi.single j 1 :=
      ExDensity.cubeEquiv_add d L ⟨_, hmem⟩ x j (by simp)
    have h2 := congrArg Subtype.val (e.injective (add_right_cancel (hstep.symm.trans h1)))
    exact ⟨j, Or.inr (by rw [h2, sub_add_cancel])⟩

section SubgraphPacking

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Centered Hubbard ground energy on the induced subgraph of `A` with `n` electrons. -/
def partH (U : ℝ) (A : Finset V) (n : ℕ) : ℝ :=
  eHub (subGraph G (· ∈ A)) U n

lemma partH_univ (U : ℝ) (n : ℕ) :
    partH G U Finset.univ n = eHub G U n := by
  let e : ↥(Finset.univ : Finset V) ≃ V :=
    ⟨Subtype.val, fun x => ⟨x, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
  exact eHub_congr e _ _ (fun _ _ => Iff.rfl) U n

omit [Fintype V] in
lemma partH_le_half_U_sub (U : ℝ) (A : Finset V) {n : ℕ} (hn : n ≤ A.card) :
    partH G U A n ≤ U / 2 * ((A.card - n : ℕ) : ℝ) := by
  have hc : Fintype.card ↥A = A.card := Fintype.card_coe A
  simpa [partH, hc] using eHub_le_half_U_sub (subGraph G (· ∈ A)) U (by rw [hc]; exact hn)

omit [Fintype V] in
lemma partH_card_nonpos (U : ℝ) (A : Finset V) :
    partH G U A A.card ≤ 0 := by
  simpa using partH_le_half_U_sub G U A le_rfl

omit [Fintype V] in
lemma partH_split (U : ℝ) {A B : Finset V} (hab : B ⊆ A) {n m : ℕ}
    (hn : n ≤ 2 * B.card) (hm : m ≤ 2 * (A \ B).card) :
    partH G U A (n + m) ≤ partH G U B n + partH G U (A \ B) m := by
  let p := fun x : ↥A => x.1 ∈ B
  let e : {x : ↥A // p x} ≃ ↥B :=
    ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hab x.2⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e' : {x : ↥A // ¬p x} ≃ ↥(A \ B) :=
    ⟨fun x => ⟨x.1.1, Finset.mem_sdiff.mpr ⟨x.1.2, x.2⟩⟩,
      fun x => ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, (Finset.mem_sdiff.mp x.2).2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h₁ : n ≤ 2 * Fintype.card {x : ↥A // p x} := by
    rw [Fintype.card_congr e, Fintype.card_coe]; exact hn
  have h₂ : m ≤ 2 * Fintype.card {x : ↥A // ¬p x} := by
    rw [Fintype.card_congr e', Fintype.card_coe]; exact hm
  have hg := hub_split_upper (subGraph G (· ∈ A)) p U n m h₁ h₂
  unfold partH
  refine hg.trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · exact eHub_congr e _ _ (fun _ _ => Iff.rfl) U n
  · exact eHub_congr e' _ _ (fun _ _ => Iff.rfl) U m

omit [Fintype V] in
/-- Pack fixed-electron-number states on disjoint subsets `B i ⊆ A` together with a fixed-sector
state on the leftover `A \ ⋃_{i ∈ I} B i`. All boundary hops vanish in the fixed-sector product. -/
theorem pack_hub_with_rest {ι : Type*} [DecidableEq ι] (U : ℝ)
    (B : ι → Finset V) (n : ι → ℕ) (I : Finset ι)
    (hd : (I : Set ι).PairwiseDisjoint B)
    (hn : ∀ i ∈ I, n i ≤ 2 * (B i).card)
    (A : Finset V) (ha : ∀ i ∈ I, B i ⊆ A)
    {r : ℕ} (hr : r ≤ 2 * (A \ I.biUnion B).card) :
    (∑ i ∈ I, n i) + r ≤ 2 * A.card ∧
    partH G U A ((∑ i ∈ I, n i) + r) ≤
      (∑ i ∈ I, partH G U (B i) (n i)) + partH G U (A \ I.biUnion B) r := by
  induction I using Finset.induction_on generalizing A with
  | empty => exact ⟨by simpa using hr, by simp⟩
  | @insert j I hjI ih =>
    have hs : (I : Set ι) ⊆ (↑(insert j I) : Set ι) := Finset.subset_insert _ _
    have hj' := Finset.mem_insert_self j I
    have hi : ∀ i ∈ I, B i ⊆ A \ B j := by
      intro i hi x hx
      have hne : i ≠ j := fun e => hjI (e ▸ hi)
      exact Finset.mem_sdiff.mpr ⟨ha i (hs hi) hx,
        Finset.disjoint_left.mp (hd (hs hi) hj' hne) hx⟩
    have hd' : (I : Set ι).PairwiseDisjoint B :=
      fun _ h₁ _ h₂ hne => hd (hs h₁) (hs h₂) hne
    have hrest_eq : (A \ B j) \ I.biUnion B = A \ (insert j I).biUnion B := by
      rw [Finset.biUnion_insert]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
    have hr' : r ≤ 2 * ((A \ B j) \ I.biUnion B).card := by
      rw [hrest_eq]; exact hr
    obtain ⟨hc, he⟩ := ih hd' (fun i hi => hn i (hs hi)) (A \ B j) hi hr'
    rw [hrest_eq] at he
    have hsub := ha j hj'
    have hn' := hn j hj'
    rw [Finset.sum_insert hjI, Finset.sum_insert hjI, add_assoc]
    constructor
    · have := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hsub] at hc
      omega
    · rw [add_assoc (partH G U (B j) (n j))]
      exact (partH_split G U hsub hn' hc).trans (add_le_add le_rfl he)

end SubgraphPacking

/-- The induced subgraph of each tile `tile i` in `(ℤ / Mℤ)^d` is isomorphic to `[0, L)^d`. -/
lemma tile_partH {d L M : ℕ} [NeZero M] (h2 : 2 ≤ L) (hm : L + 2 ≤ M)
    (i : Tiles d L M) (U : ℝ) (n : ℕ) :
    partH (torusGraph d M) U (tile (d := d) (L := L) (M := M) i) n = openCubeHub d L U n := by
  let z := tileStart (d := d) (L := L) (M := M) i
  let q := tile (d := d) (L := L) (M := M) i
  let e := TorusBox.cubeEquiv h2 hm z (· ∈ q) (fun _ => Iff.rfl)
  unfold partH openCubeHub
  refine (eHub_congr e _ _ (fun v w => ?_) U n).symm
  change (∃ j : Fin d, w.1 = v.1 + Pi.single j 1 ∨ v.1 = w.1 + Pi.single j 1) ↔
    TorusBox.cubePt z v.1 ≠ TorusBox.cubePt z w.1 ∧
    ∃ j : Fin d, TorusBox.cubePt z w.1 = TorusBox.cubePt z v.1 + Pi.single j 1 ∨
      TorusBox.cubePt z v.1 = TorusBox.cubePt z w.1 + Pi.single j 1
  simp only [TorusBox.cubePt_step hm z v.2 w.2, TorusBox.cubePt_step hm z w.2 v.2]
  refine ⟨fun hvw => ⟨fun he => ?_, hvw⟩, fun hvw => hvw.2⟩
  have he' := TorusBox.cubePt_inj hm z v.2 w.2 he
  rw [he'] at hvw
  exact (latGraph d).loopless.irrefl w.1 hvw

end FixedU
