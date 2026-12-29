-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Branches
public import ExactHubbard.FullCharge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {i : ℕ} {a : V d L} {U b : ℝ}

lemma positive_scale (hU : 0 < U) (i : ℕ) : 0 < G.scale U i :=
  div_pos (Nat.cast_pos.mpr (Nat.mul_pos (G.positive i) G.grid.positive))
    (HubbardSurface.polaronR_pos d hU)

lemma center_base {i : ℕ} (hi : i ≤ G.k) (ha : a ∈ G.centers i) :
    a ∈ G.baseSet i a := by
  rw [G.corners_eq hi ha,mem_subCorners_iff (G.level_fits hi) ha]
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j =>
    (dvd_mul_left G.q (G.mult i)).trans ((Finset.mem_filter.mp ha).2 j)⟩,
    cornerOf_self (G.level_fits hi) ha⟩

lemma base_card (hi : i ≤ G.k) (_ha : a ∈ G.centers i) :
    (G.baseSet i a).card = G.mult i ^ d.toNat :=
  card_gridBox G.grid.positive (Nat.le_of_dvd (NeZero.pos L) (G.level_fits hi)) a

lemma block_sum (hU : 0 < U) (X : Occupation d L) (hi : i ≤ G.k)
    (ha : a ∈ G.centers i) :
    ∑ x ∈ G.baseSet i a, G.u U X 0 x = ((G.baseSet i a).card:ℝ) * G.u U X i a := by
  have h0 : ∀ x ∈ G.baseSet i a, G.u U X 0 x =
      G.cubeCharge X x / (rhoStarConst d * G.scale U 0 ^ d.toNat) := by
    intro x hx
    simp only [u,χsq,G.base_eq (G.included hi ha hx),Finset.sum_singleton,cubeCharge]
  have he : G.scale U i = G.mult i * G.scale U 0 := by
    rw [scale,scale,sideAt,sideAt,G.base,one_mul,Nat.cast_mul,mul_div_assoc]
  rw [Finset.sum_congr rfl h0,← Finset.sum_div,G.base_card hi ha,Nat.cast_pow,u,he,mul_pow]
  simp only [χsq,Finset.sum_mul,cubeCharge]
  rw [Finset.sum_comm]
  have hm : 0 < (G.mult i:ℝ) := Nat.cast_pos.mpr (G.positive i)
  have hr := Sec1.rhoStarConst_pos d
  have hs := G.positive_scale hU 0
  field_simp

lemma child_centers {y : V d L} (hy : y ∈ G.children i a) : y ∈ G.centers (i-1) :=
  (Finset.mem_inter.mp hy).1

lemma children_sum (hi : i ≤ G.k) (ha : a ∈ G.centers i) (w : V d L → ℝ) :
    ∑ x ∈ G.baseSet i a, w x =
      ∑ y ∈ G.children i a, ∑ x ∈ G.baseSet (i-1) y, w x := by
  have hc : G.children i a = subCorners d L (G.sideAt (i-1)) (G.sideAt i) a := by
    ext x; simp [children,subCorners,centers]
  rw [G.corners_eq hi ha,hc,← biUnion_subCorners_trans (G.level_dvd (Nat.sub_le i 1))
    (G.level_fits hi) ha,Finset.sum_biUnion (subCorners_disjoint_on
      (G.level_fits (show i-1 ≤ G.k by omega)) (subCorners_subset _))]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [G.corners_eq (by omega : i-1 ≤ G.k) (subCorners_subset _ hy)]

lemma on_open (hs : G.reached s) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (he : G.expanded s i a) (v w : V d L → ℝ)
    (h : ∀ y ∈ G.centers (i-1), G.tag s (i-1) y ≠ .none →
      ∑ x ∈ G.baseSet (i-1) y, v x ≤ ∑ x ∈ G.baseSet (i-1) y, w x) :
    ∑ x ∈ G.baseSet i a, v x ≤ ∑ x ∈ G.baseSet i a, w x := by
  obtain ⟨_,_,_,_,hall⟩ := G.opening hs hi ha he
  rw [G.children_sum hi ha v,G.children_sum hi ha w]
  exact Finset.sum_le_sum fun y hy => h y (G.child_centers hy) (hall y hy)

lemma on_tips (hs : G.reached s) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hp : G.tag s i a ≠ .none) (v w : V d L → ℝ)
    (h : ∀ j ≤ i, ∀ y ∈ G.centers j, G.tag s j y ≠ .none → ¬G.expanded s j y →
      ∑ x ∈ G.baseSet j y, v x ≤ ∑ x ∈ G.baseSet j y, w x) :
    ∑ x ∈ G.baseSet i a, v x ≤ ∑ x ∈ G.baseSet i a, w x := by
  induction i generalizing a with
  | zero => exact h 0 le_rfl a ha hp (fun he => Nat.lt_irrefl _ he.1)
  | succ i ih =>
    by_cases he : G.expanded s (i+1) a
    · refine G.on_open hs hi ha he v w ?_
      intro y hy hm
      exact ih (by omega) hy hm (fun j hj => h j (by omega))
    · exact h _ le_rfl a ha hp he

end ExactHubbard.Layout
