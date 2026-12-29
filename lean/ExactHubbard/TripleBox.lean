-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Nesting
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- Adapted from `cubes3_exists_gridBox` in WeakExchange/PlanIsoperim.lean,
Copyright (C) Dave Goel 2026--now. See LICENSE.
Apply the level-zero result to the grid of block corners, then subdivide
each block using the arbitrary integer multiplier `G.mult i`. -/
lemma triple_box {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    ∃ (m : ℕ) (o : V d L), m * G.q ≤ L ∧ o ∈ corners d L G.q ∧
      G.triple i a = gridBox d L G.q m o := by
  have hL := G.level_fits hi
  have hL₀ : blockSide (G.sideAt i) 0 ∣ L := by
    simpa only [blockSide_zero] using hL
  have ha₀ : a ∈ corners d L (blockSide (G.sideAt i) 0) := by
    simpa only [blockSide_zero, centers] using ha
  obtain ⟨n, o, _, hn, ho, hbox⟩ :=
    WeakExchange.Grid.cubes3_exists_gridBox hL₀ ha₀
  have hsub : G.front i a ⊆ corners d L (G.sideAt i) :=
    Finset.filter_subset _ _
  have hf : G.front i a = gridBox d L (G.sideAt i) n o := by
    have hnbr : neighborBlocks d L (G.sideAt i) 0 a = G.front i a := by
      simp only [neighborBlocks, blockSide_zero, front, centers]
    calc
      G.front i a = (G.front i a).biUnion (fun b => {b}) := by
        ext x
        simp
      _ = cubes3 d L (G.sideAt i) 0 a := by
        rw [cubes3, hnbr]
        refine Finset.biUnion_congr rfl fun b hb => ?_
        exact (baseCubes_zero hL (hsub hb)).symm
      _ = gridBox d L (G.sideAt i) n o := hbox
  have hmL : n * G.mult i * G.q ≤ L := by
    rw [mul_assoc]
    exact hn
  have hoq : o ∈ corners d L G.q := by
    rw [corners, Finset.mem_filter] at ho ⊢
    exact ⟨Finset.mem_univ _, fun c =>
      (dvd_mul_left G.q (G.mult i)).trans (ho.2 c)⟩
  refine ⟨n * G.mult i, o, hmL, hoq, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · -- Combine the block offset and the offset inside the block.
    intro x hx
    rw [triple, hf, Finset.mem_biUnion] at hx
    obtain ⟨b, hb, hx⟩ := hx
    rw [gridBox, Finset.mem_image] at hb
    rcases hb with ⟨v, hv, rfl⟩
    rw [baseSet, gridBox, Finset.mem_image] at hx
    rcases hx with ⟨w, hw, rfl⟩
    rw [mem_latBox_zero] at hv hw
    rw [gridBox, Finset.mem_image]
    refine ⟨fun c => v c * (G.mult i : ℤ) + w c, ?_, ?_⟩
    · rw [mem_latBox_zero]
      intro c
      have hm : (0 : ℤ) ≤ (G.mult i : ℤ) := Nat.cast_nonneg _
      refine ⟨add_nonneg (mul_nonneg (hv c).1 hm) (hw c).1, ?_⟩
      have hv' : v c + 1 ≤ (n : ℤ) := by
        have h := (hv c).2
        omega
      have h := mul_le_mul_of_nonneg_right hv' hm
      rw [add_mul, one_mul] at h
      rw [Nat.cast_mul]
      linarith only [h, (hw c).2]
    · funext c
      dsimp only [stepBy, sideAt]
      push_cast
      ring
  · -- The blocks in the front have pairwise disjoint sets of base corners.
    have hu : G.triple i a =
        (G.front i a).biUnion (subCorners d L G.q (G.sideAt i)) := by
      unfold triple
      refine Finset.biUnion_congr rfl fun b hb => ?_
      exact G.corners_eq hi (hsub hb)
    have hside : G.mult i * G.q ≤ L :=
      Nat.le_of_dvd (NeZero.pos L) hL
    have hc (b : V d L) (hb : b ∈ G.front i a) :
        (subCorners d L G.q (G.sideAt i) b).card = G.mult i ^ d.toNat := by
      rw [← G.corners_eq hi (hsub hb), baseSet,
        card_gridBox G.grid.positive hside b]
    apply le_of_eq
    rw [card_gridBox G.grid.positive hmL o, hu,
      Finset.card_biUnion (subCorners_disjoint_on (Q₁ := G.q) hL hsub),
      Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, hf,
      card_gridBox (pos_of_dvd_L hL) hn o, Nat.mul_pow]

end Layout

end ExactHubbard
