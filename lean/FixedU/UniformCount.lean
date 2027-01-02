-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.WindowRead
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Count
variable {d : Dim} {L q k j M : ℕ} [NeZero L] {J b : ℝ} (D : Grid d L q)
variable {st : PlanState d L} {X : SetOfSites d L}

/-- Ignore void cubes, which can have a small positive smoothed count,
but contain no holes in their hard interior. -/
def used (J : ℝ) (st : PlanState d L) (X : SetOfSites d L) (a : Sites d L) : ℝ :=
  if st.u a ≠ .void then D.occ J a X else 0

def price (J : ℝ) (st : PlanState d L) (X : SetOfSites d L) (a : Sites d L) : ℝ :=
  (if st.u a ≠ .void then 6 else 0) +
    if (st.u a).mixed then 1 + D.occ J a X else 0

lemma used_le (hJ : 0 < J) (st : PlanState d L) (X : SetOfSites d L) (a : Sites d L) :
    used D J st X a ≤ D.occ J a X := by
  unfold used
  split <;> [exact le_rfl; exact D.occ_nonneg hJ _ _]

lemma price_ge (hJ : 0 < J) (st : PlanState d L) (X : SetOfSites d L) (a : Sites d L) :
    6 * (if (st.u a).rich then (1:ℝ) else 0) ≤ price D J st X a := by
  have := D.occ_nonneg hJ a X
  cases h : st.u a <;> norm_num [price,h,Kind.rich,Kind.mixed] <;> linarith

/-- Group all the sites in a deep block before using their upper
occupation estimate. Unread cubes have no separate upper bound. -/
lemma read_sum (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hk : blockSide q k ∣ L) {p : Sites d L} (hp : p ∈ corners d L (blockSide q k)) :
    ∑ a ∈ baseCubes d L q k p, used D J st X a ≤
      ∑ a ∈ baseCubes d L q k p, price D J st X a := by
  let A := baseCubes d L q k p
  let K := st.goodCubes q b k p
  have hr := hcl.1 p hp
  have hK : K ⊆ A := st.goodCubes_subset b hk hp
  have hlo := PlanState.rich_card_ge_goodCubes hb.le hcl le_rfl hk hp hr
  have hhi := (D.sum_occ_goodCubes_bounds hJ hb.le hcl hfit le_rfl hk hp hr).2
  have hc : (2 + outerMargin b k) ≤ 6 * (1-b/8) := by
    linarith [outerMargin_le_two_mul hb.le k]
  rw [← Finset.sum_sdiff hK,← Finset.sum_sdiff hK (f := price D J st X)]
  apply add_le_add
  · refine Finset.sum_le_sum fun a ha => ?_
    obtain ⟨haA,haK⟩ := Finset.mem_sdiff.mp ha
    have hn := PlanState.not_rich_of_not_mem_goodCubes hcl le_rfl hk hp hr haA haK
    have hf := hfit.1 a (baseCubes_subset p haA)
    cases h : st.u a <;> simp [h,Kind.rich] at hn
    all_goals
      rw [h] at hf
      norm_num [used,price,h,Kind.mixed]
    all_goals first | linarith | linarith [hf.1]
  · calc
      _ ≤ ∑ a ∈ K, D.occ J a X := Finset.sum_le_sum fun a _ => used_le D hJ st X a
      _ ≤ 6 * ((K.filter fun a => (st.u a).rich).card : ℝ) := by
        refine hhi.trans ((mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)).trans ?_)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hlo (by norm_num)
      _ ≤ _ := by
        rw [← Finset.sum_boole,Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => price_ge D hJ st X a

lemma aggregate {A : Finset (Sites d L)} {Q : ℕ}
    (hL : Q ∣ L) (ha : A ⊆ corners d L Q) (f g : Sites d L → ℝ)
    (hh : ∀ p ∈ A, ∑ a ∈ subCorners d L q Q p, f a ≤ ∑ a ∈ subCorners d L q Q p, g a) :
    ∑ a ∈ A.biUnion (subCorners d L q Q), f a ≤
      ∑ a ∈ A.biUnion (subCorners d L q Q), g a := by
  rw [Finset.sum_biUnion (subCorners_disjoint_on hL ha),
      Finset.sum_biUnion (subCorners_disjoint_on hL ha)]
  exact Finset.sum_le_sum hh

lemma triple_sum (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hkj : k ≤ j) (hj : blockSide q j ∣ L) (p : Sites d L) :
    ∑ a ∈ cubes3 d L q j p, used D J st X a ≤
      ∑ a ∈ cubes3 d L q j p, price D J st X a := by
  have hk := (blockSide_dvd_of_le q hkj).trans hj
  apply aggregate hj (Finset.filter_subset _ _)
  intro z hz
  have hzc := (Finset.mem_filter.mp hz).1
  rw [← biUnion_subCorners_trans (blockSide_dvd_of_le q hkj) hj hzc]
  exact aggregate hk (subCorners_subset z) _ _ fun c hc =>
    read_sum D hJ hb hb' hcl hfit hk (subCorners_subset z hc)

end Count

end FixedU
