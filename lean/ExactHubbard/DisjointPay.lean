-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Collar
public import ExactHubbard.FullCharge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
open scoped Classical
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- Distinct blocks of the same level have disjoint sets of base corners. -/
lemma baseSet_disjoint {i : ℕ} (hi : i ≤ G.k) :
    (G.centers i : Set (V d L)).PairwiseDisjoint (G.baseSet i) := by
  intro a ha b hb hne
  change Disjoint (G.baseSet i a) (G.baseSet i b)
  rw [G.corners_eq hi ha, G.corners_eq hi hb]
  exact subCorners_disjoint (Q₁ := G.q) (G.level_fits hi) ha hb hne

/-- Summation over the partition into blocks at level i. -/
lemma sum_baseSet_eq {i : ℕ} (hi : i ≤ G.k) (f : V d L → ℝ) :
    ∑ a ∈ G.centers i, ∑ z ∈ G.baseSet i a, f z = ∑ z ∈ G.centers 0, f z := by
  have h : (G.centers i).biUnion (G.baseSet i) = G.centers 0 := by
    rw [G.centers_zero, ← biUnion_subCorners (Q₁ := G.q) (G.level_fits hi)]
    refine Finset.biUnion_congr rfl fun a ha => ?_
    exact G.corners_eq hi ha
  rw [← Finset.sum_biUnion (G.baseSet_disjoint hi), h]

/-- Each block belongs to the fronts of at most 3^d blocks. -/
lemma sum_front_le {i : ℕ} (hi : i ≤ G.k) (f : V d L → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    ∑ a ∈ G.centers i, ∑ z ∈ G.front i a, f z ≤
      (3:ℝ)^d.toNat * ∑ z ∈ G.centers i, f z := by
  have hL := G.level_fits hi
  simp only [front, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf z)
  have hsub : (G.centers i).filter (fun a => torusMaxDist z a ≤ G.sideAt i) ⊆
      neighborhood d (G.sideAt i) 1 z := by
    intro a ha
    obtain ⟨ha,hd⟩ := Finset.mem_filter.mp ha
    rw [torusMaxDist_comm] at hd
    obtain ⟨v,hv,he⟩ := near_offset (d := d) (r := 1) (pos_of_dvd_L hL) hL ha hz
      (by simpa only [near, one_mul] using hd)
    exact Finset.mem_image.mpr ⟨v, Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_Icc.mpr (hv j), he.symm⟩
  have hc : (neighborhood d (G.sideAt i) 1 z).card ≤ 3^d.toNat := by
    simpa using neighborhood_card (q := G.sideAt i) (r := 1) z
  exact_mod_cast (Finset.card_le_card hsub).trans hc

lemma sum_triple_le {i : ℕ} (hi : i ≤ G.k) (f : V d L → ℝ)
    (hf : ∀ z, 0 ≤ f z) :
    ∑ a ∈ G.centers i, ∑ z ∈ G.triple i a, f z ≤
      (3:ℝ)^d.toNat * ∑ z ∈ G.centers 0, f z := by
  calc
    _ = ∑ a ∈ G.centers i, ∑ b ∈ G.front i a, ∑ z ∈ G.baseSet i b, f z := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs : G.front i a ⊆ G.centers i := Finset.filter_subset _ _
      have hd : (G.front i a : Set (V d L)).PairwiseDisjoint (G.baseSet i) :=
        (G.baseSet_disjoint hi).subset hs
      rw [triple, Finset.sum_biUnion hd]
    _ ≤ (3:ℝ)^d.toNat * ∑ b ∈ G.centers i, ∑ z ∈ G.baseSet i b, f z :=
      G.sum_front_le hi (fun b => ∑ z ∈ G.baseSet i b, f z)
        (fun _ => Finset.sum_nonneg fun z _ => hf z)
    _ = _ := by rw [G.sum_baseSet_eq hi f]

/-- For the pair contribution to the payment, enlarge the sum over the
second endpoint to all base corners. The multiplicity bound then applies
to the first endpoint alone. -/
private lemma sum_pay_le (U : ℝ) (s : G.Record) (X : Occupation d L)
    {i : ℕ} (A : V d L → SetOfSites d L) (C : ℝ)
    (hsub : ∀ a ∈ G.centers i, A a ⊆ G.centers 0)
    (hsum : ∀ f : V d L → ℝ, (∀ z, 0 ≤ f z) →
      ∑ a ∈ G.centers i, ∑ z ∈ A a, f z ≤ C * ∑ z ∈ G.centers 0, f z) :
    ∑ a ∈ G.centers i, G.pay U s X (A a) ≤ C * G.pay U s X (G.centers 0) := by
  unfold pay
  rw [Finset.sum_add_distrib, mul_add]
  apply add_le_add
  · apply hsum
    intro z
    split <;> positivity
  · let p := fun x y => if G.kind s x = .full ∧ G.kind s y = .void ∧
        torusMaxDist x y ≤ G.q then (1:ℝ) else 0
    have hp (x y) : 0 ≤ p x y := by unfold p; split <;> positivity
    calc
      _ ≤ ∑ a ∈ G.centers i, ∑ x ∈ A a, ∑ y ∈ G.centers 0, p x y :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun x _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (hsub a ha) fun y _ _ => hp x y
      _ ≤ _ := hsum (fun x => ∑ y ∈ G.centers 0, p x y)
        (fun x => Finset.sum_nonneg fun y _ => hp x y)

/-- The sum of the payments of all blocks at one level is bounded by
the total payment. -/
theorem sum_pay_baseSet (U : ℝ) (s : G.Record) (X : Occupation d L)
    {i : ℕ} (hi : i ≤ G.k) :
    ∑ a ∈ G.centers i, G.pay U s X (G.baseSet i a) ≤
      G.pay U s X (G.centers 0) := by
  simpa only [one_mul] using
    (G.sum_pay_le U s X (i := i) (G.baseSet i) 1
      (fun _ ha => G.included hi ha)
      (fun f _ => by rw [one_mul, G.sum_baseSet_eq hi f]))

/-- The sum of the payments of the triples at one level costs at most
3^d times the total payment. -/
theorem sum_pay_triple (U : ℝ) (s : G.Record) (X : Occupation d L)
    {i : ℕ} (hi : i ≤ G.k) :
    ∑ a ∈ G.centers i, G.pay U s X (G.triple i a) ≤
      (3:ℝ)^d.toNat * G.pay U s X (G.centers 0) := by
  refine G.sum_pay_le U s X (i := i) (G.triple i) (3^d.toNat) ?_
    (G.sum_triple_le hi)
  intro a _ z hz
  obtain ⟨b,hb,hz⟩ := Finset.mem_biUnion.mp hz
  exact G.included hi (Finset.mem_filter.mp hb).1 hz

/-- At any site at most 2^d block cutoffs of a given level are nonzero. -/
theorem support_overlap {i : ℕ} (hi : i ≤ G.k) (x : V d L) :
    (∑ a ∈ G.centers i, if x ∈ G.support i a then (1:ℝ) else 0) ≤
      (2:ℝ)^d.toNat := by
  let w := fun z => if G.grid.χ z x ≠ 0 then (1:ℝ) else 0
  have hw (z) : 0 ≤ w z := by unfold w; split <;> positivity
  calc
    _ ≤ ∑ a ∈ G.centers i, ∑ z ∈ G.baseSet i a, w z := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hx : x ∈ G.support i a
      · rw [ite_eq_left hx]
        have hn : (∑ z ∈ G.baseSet i a, G.grid.χ z x ^ 2) ≠ 0 :=
          (Finset.mem_filter.mp hx).2
        obtain ⟨z,hz,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        have hχ : G.grid.χ z x ≠ 0 := fun he => hne (by simp [he])
        exact (show (1:ℝ) ≤ w z by simp [w,hχ]).trans
          (Finset.single_le_sum (f := w) (fun y _ => hw y) hz)
      · rw [ite_eq_right hx]
        exact Finset.sum_nonneg fun z _ => hw z
    _ = ∑ z ∈ G.centers 0, w z := G.sum_baseSet_eq hi w
    _ ≤ _ := by
      unfold w
      rw [G.centers_zero, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      exact_mod_cast G.grid.overlap x

end Layout

end ExactHubbard
