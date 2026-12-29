-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Completion
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- Adapted from the fixed-ratio box calculation in
WeakExchange/PlanIsoperim.lean, Copyright (C) Dave Goel 2026--now.
This version permits every integer multiplier. -/
lemma subCorners_gridBox {q m : ℕ} (hL : (q * m) ∣ L)
    {b : Sites d L} (hb : b ∈ corners d L ((q * m))) :
    subCorners d L q (q * m) b = gridBox d L q (m) b := by
  have hqL : q ∣ L := (dvd_mul_right q m).trans hL
  have hq : 0 < q := pos_of_dvd_L hqL
  have hmL : m * q ≤ L := by
    rw [mul_comm]; exact Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨v, hv, rfl⟩
    rw [mem_latBox_zero] at hv
    rw [subCorners, Finset.mem_filter, mem_cube_of_corner hL hb]
    have hbq : b ∈ corners d L q := by
      rw [corners, Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, fun c => (dvd_mul_right q m).trans (hb.2 c)⟩
    refine ⟨step_corner hqL hbq v, fun c => ?_⟩
    let n := (v c).toNat
    have hn : (n : ℤ) = v c := Int.toNat_of_nonneg (hv c).1
    have hlt_n : n < m := by
      have h1 : (n : ℤ) < ((m : ℕ) : ℤ) := hn.symm ▸ (hv c).2
      exact_mod_cast h1
    have hlt_q : (b c).val + q * n < (b c).val + (q * m) := by
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hlt_n hq) _
    have hle_L := corner_val_add_le hL hb c
    have hstep_eq : stepBy q b v c = (((b c).val + q * n : ℕ) : ZMod L) := by
      dsimp only [stepBy]
      rw [← hn, Int.cast_natCast, ← Nat.cast_mul]
      symm
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hstep_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact ⟨Nat.le_add_right _ _, hlt_q⟩
  · rw [card_subCorners (dvd_mul_right q m) hL hb,Nat.mul_div_cancel_left _ hq,card_gridBox hq hmL b]

lemma level_fits {i : ℕ} (hi : i ≤ G.k) : G.sideAt i ∣ L :=
  (G.level_dvd hi).trans G.fits

lemma corners_eq {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    G.baseSet i a = subCorners d L G.q (G.sideAt i) a := by
  have hd := G.level_fits hi
  unfold centers sideAt at ha
  unfold sideAt at hd
  rw [mul_comm (G.mult i) G.q] at ha hd
  rw [baseSet,sideAt,mul_comm (G.mult i) G.q]
  exact (subCorners_gridBox hd ha).symm

lemma base_eq {a : V d L} (ha : a ∈ G.centers 0) : G.baseSet 0 a = {a} := by
  rw [G.corners_eq (Nat.zero_le _) ha]
  have he : G.sideAt 0 = G.q := by simp [sideAt,G.base]
  rw [he]
  exact subCorners_self G.grid.divides (by simpa [centers,he] using ha)

lemma centers_zero : G.centers 0 = corners d L G.q := by simp [centers,sideAt,G.base]

lemma included {i : ℕ} (hi : i ≤ G.k) {a : V d L} (ha : a ∈ G.centers i) :
    G.baseSet i a ⊆ G.centers 0 := by
  rw [G.corners_eq hi ha,G.centers_zero]
  exact subCorners_subset _

/-- Overlapping blocks at two scales are nested. -/
lemma nested_of_meet {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.k)
    {a b : V d L} (ha : a ∈ G.centers i) (hb : b ∈ G.centers j)
    {x : V d L} (hx : x ∈ G.baseSet i a) (hy : x ∈ G.baseSet j b) :
    G.baseSet i a ⊆ G.baseSet j b := by
  have hi := hij.trans hj
  have hI := G.level_fits hi
  have hJ := G.level_fits hj
  rw [G.corners_eq hi ha, mem_subCorners_iff hI ha] at hx
  rw [G.corners_eq hj hb, mem_subCorners_iff hJ hb] at hy
  rw [G.corners_eq hi ha, G.corners_eq hj hb]
  intro z hz
  rw [mem_subCorners_iff hI ha] at hz
  rw [mem_subCorners_iff hJ hb]
  refine ⟨hz.1,?_⟩
  rw [← cornerOf_idem (G.level_dvd hij) hJ z,hz.2,← hx.2,
      cornerOf_idem (G.level_dvd hij) hJ x,hy.2]

end Layout

end ExactHubbard
