-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.UniformCount
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace Count
variable {d : Dim} {L q k j M : ℕ} [NeZero L] {J b : ℝ} (D : Grid d L q)
variable {st : PlanState d L} {X : SetOfSites d L}

lemma price_sum (hJ : 0 < J) (st : PlanState d L) (X A : SetOfSites d L) :
    ∑ a ∈ A, price D J st X a ≤
      6 * ((A.filter fun a => (st.u a).rich).card : ℝ) +
      (7 + 6 * width d J q ^ d.toNat) * D.payOn J st.u X A := by
  have h1 := D.nonvoid_le hJ st.u X A
  have h2 : (∑ a ∈ A, if st.u a ≠ .void then (6:ℝ) else 0) =
      ((A.filter fun a => st.u a ≠ .void).card : ℝ) * 6 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have h3 : (∑ a ∈ A, if (st.u a).mixed then 1 + D.occ J a X else 0) ≤
      D.payOn J st.u X A := by
    have := polaronR_pos d (show 0 < 4/J by positivity)
    unfold Grid.payOn width
    refine (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ?_)).trans (le_add_of_nonneg_right (by positivity))
    split <;> norm_num
  unfold price
  rw [Finset.sum_add_distrib,h2]
  linarith only [h1,h3]

lemma occupied_majorant (hfit : D.stateFits J b k st X)
    {x : Sites d L} (hx : x ∈ X) :
    1 / (2:ℝ)^d.toNat ≤
      if st.u (cornerOf d L q x) ≠ .void then D.χ (cornerOf d L q x) x ^ 2 else 0 := by
  have ha := cornerOf_mem_corners q x
  have hmem := mem_cube_cornerOf D.divides x
  have hv : st.u (cornerOf d L q x) ≠ .void := by
    intro he
    have h := hfit.1 _ ha
    rw [he] at h
    exact Finset.disjoint_left.mp (D.void_empty ha h) hmem hx
  rw [ite_eq_left hv]
  exact D.onCube _ ha _ hmem

lemma hard_charge (hJ : 0 < J) (hfit : D.stateFits J b k st X)
    (hj : blockSide q j ∣ L) {z p : Sites d L}
    (hp : p ∈ corners d L (blockSide q j)) (hz : z ∈ cube (blockSide q j) p) :
    ((X ∩ cube (blockSide q j) z).card : ℝ) ≤
      (2:ℝ)^d.toNat * (rhoStarConst d * width d J q ^ d.toNat) *
        ∑ a ∈ cubes3 d L q j p, used D J st X a := by
  let A := cubes3 d L q j p
  let B := X ∩ cube (blockSide q j) z
  let F := fun (x a : Sites d L) => if st.u a ≠ .void then D.χ a x ^ 2 else 0
  have hf (x a : Sites d L) : 0 ≤ F x a := by unfold F; split <;> positivity
  have hs : 0 < width d J q :=
    div_pos (Nat.cast_pos.mpr D.positive) (polaronR_pos d (by positivity))
  have ht : 0 < rhoStarConst d * width d J q ^ d.toNat :=
    mul_pos (Sec1.rhoStarConst_pos d) (pow_pos hs _)
  rw [mul_assoc,← div_le_iff₀' (by positivity : (0:ℝ) < 2^d.toNat)]
  calc
    _ = ∑ _x ∈ B, 1 / (2:ℝ)^d.toNat := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ ∑ x ∈ B, ∑ a ∈ A, F x a := by
      refine Finset.sum_le_sum fun x hx => ?_
      have h := Finset.mem_inter.mp hx
      exact (occupied_majorant D hfit h.1).trans
        (Finset.single_le_sum (f := F x) (fun a _ => hf x a) (corner_in_triple hj hp hz h.2))
    _ ≤ ∑ x ∈ X, ∑ a ∈ A, F x a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
        fun x _ _ => Finset.sum_nonneg fun a _ => hf x a
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : st.u a ≠ .void
      · simp only [F,ite_eq_left ha,used,Grid.occ,mul_div_cancel₀ _ ht.ne',blockCount]
      · simp [used,ha,F]

theorem triple_bound (hJ : 0 < J) (hb : 0 < b) (hb' : b ≤ 1/8)
    (hcl : st.IsClosed q M k b) (hfit : D.stateFits J b k st X)
    (hkj : k ≤ j) (hj : blockSide q j ∣ L) {z p : Sites d L}
    (hp : p ∈ corners d L (blockSide q j)) (hz : z ∈ cube (blockSide q j) p) :
    let A := cubes3 d L q j p
    ((X ∩ cube (blockSide q j) z).card : ℝ) ≤
      (2:ℝ)^d.toNat * (rhoStarConst d * width d J q ^ d.toNat) *
        (6 * ((A.filter fun a => (st.u a).rich).card : ℝ) +
          (7 + 6 * width d J q ^ d.toNat) * D.payOn J st.u X A) := by
  intro A
  have := Sec1.rhoStarConst_pos d
  have := polaronR_pos d (show 0 < 4/J by positivity)
  exact (hard_charge D hJ hfit hj hp hz).trans (mul_le_mul_of_nonneg_left
    ((triple_sum D hJ hb hb' hcl hfit hkj hj p).trans (price_sum D hJ st X A))
    (by unfold width; positivity))

end Count

end FixedU
