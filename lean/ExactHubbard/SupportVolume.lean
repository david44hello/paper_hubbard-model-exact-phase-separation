-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BlockSums
public import WeakExchange.AbsorbDist
public import WeakExchange.OutsideLabels
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- The support of a block cutoff is covered by the enlarged base cubes
of the block, including across the periodic boundary. -/
lemma support_volume {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    ((G.support i a).card : ℝ) ≤ (4 : ℝ) ^ d.toNat * (G.sideAt i : ℝ) ^ d.toNat := by
  have hbase := G.included hi ha
  rw [G.centers_zero] at hbase
  have hcover : G.support i a ⊆ (G.baseSet i a).biUnion (enlarged d L G.q) := by
    intro x hx
    have hn : (∑ z ∈ G.baseSet i a, G.grid.χ z x ^ 2) ≠ 0 :=
      (Finset.mem_filter.mp hx).2
    obtain ⟨z,hz,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hχ : G.grid.χ z x ≠ 0 := fun he => hne (by simp [he])
    obtain ⟨y,hy,hxy⟩ := G.grid.support z (hbase hz) x hχ
    have hc := cornerOf_mem_corners (d := d) G.q x
    have hxc := mem_cube_cornerOf (d := d) G.grid.divides x
    have hd := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1)
      G.grid.positive G.grid.divides hc (hbase hz) hxc hy (by omega)
    rw [one_mul] at hd
    refine Finset.mem_biUnion.mpr ⟨z,hz,?_⟩
    rw [enlarged,Finset.mem_biUnion]
    exact ⟨cornerOf d L G.q x,Finset.mem_filter.mpr ⟨hc,hd⟩,hxc⟩
  have hcard : (G.support i a).card ≤ (4 * G.sideAt i) ^ d.toNat := by
    calc
      (G.support i a).card
          ≤ ((G.baseSet i a).biUnion (enlarged d L G.q)).card :=
            Finset.card_le_card hcover
      _ ≤ ∑ z ∈ G.baseSet i a, (enlarged d L G.q z).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ G.baseSet i a, (3 * G.q) ^ d.toNat :=
            Finset.sum_le_sum fun z hz =>
              Outside.enlarged_card_le G.grid.positive G.grid.divides (hbase hz)
      _ = (3 * G.sideAt i) ^ d.toNat := by
            rw [Finset.sum_const,smul_eq_mul,G.base_card hi ha,← Nat.mul_pow,
              sideAt,mul_left_comm (G.mult i) 3 G.q]
      _ ≤ (4 * G.sideAt i) ^ d.toNat :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)) _
  rw [← mul_pow]
  exact_mod_cast hcard

end Layout

end ExactHubbard
