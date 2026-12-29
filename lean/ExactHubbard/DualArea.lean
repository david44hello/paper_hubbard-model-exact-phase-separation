-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubicLayer
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open GluePrice Absorb
variable {L r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {B I : Region .d3 L} {π : Law (Region .d3 L)}

lemma planes_centered (hL : 3 ≤ L) (h : G.DualSurface s r B π) (hi : 0 < π.weight I)
    (z : V .d3 L) (hz : z ∈ corners .d3 L G.q) (j : Fin Dim.d3.toNat) :
    ((planes .d3 (I ∪ B) (cube G.q z) j).card:ℝ) ≤ 12 := by
  by_cases hc : z ∈ G.collar s (G.M-1)
  · exact (h I hi).2 z hc j
  suffices he : planes .d3 (I ∪ B) (cube G.q z) j = ∅ by simp [he]
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨x,hx,_⟩ := Finset.mem_image.mp ha
  obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
  have _ : Fact (1 < L) := ⟨by omega⟩
  have hadj : (torusGraph Dim.d3.toNat L).Adj x (x + (Pi.single j (1 : ZMod L) : Sites .d3 L)) := by
    refine ⟨fun he => ?_, j, Or.inl rfl⟩
    have hv := congrFun he j
    simp [one_ne_zero] at hv
  have hr : x ∈ rim .d3 (I ∪ B) ∪ rim .d3 (I ∪ B)ᶜ := by
    by_cases hh : x ∈ I ∪ B
    · have hn : x + (Pi.single j (1 : ZMod L) : Sites .d3 L) ∉ I ∪ B := fun h' => hx' (iff_of_true hh h')
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(x,x+(Pi.single j (1 : ZMod L) : Sites .d3 L)),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hh,Finset.mem_compl.mpr hn⟩,hadj⟩,rfl⟩)
    have hn : x + (Pi.single j (1 : ZMod L) : Sites .d3 L) ∈ I ∪ B := by_contra fun h' => hx' (iff_of_false hh h')
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(x,x+(Pi.single j (1 : ZMod L) : Sites .d3 L)),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hh,Finset.mem_compl.mpr (fun ht => Finset.mem_compl.mp ht hn)⟩,hadj⟩,rfl⟩)
  have hs := (h I hi).1 x hr
  have he := Whitney.eq_cornerOf_of_mem_cube G.grid.divides
    (Outside.siteCorner_mem_corners G.grid.positive x) (Outside.mem_cube_siteCorner G.grid.positive x)
  rw [he,← Whitney.eq_cornerOf_of_mem_cube G.grid.divides hz hx] at hs
  exact hc hs

lemma cover_shift {d : Dim} (D : Layout d L) (z : V d L) :
    cube D.q z ⊆ (neighborhood d D.q 1 (D.foot z)).biUnion (cube D.q) := by
  intro x hx
  have hd := Whitney.torusMaxDist_lt_of_mem_cube D.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) D.grid.divides) hx (Whitney.self_mem_cube D.grid.positive z)
  have hz : D.foot z ∈ corners d L D.q := cornerOf_mem_corners _ _
  have he : D.foot x ∈ corners d L D.q := cornerOf_mem_corners _ _
  exact Finset.mem_biUnion.mpr ⟨D.foot x,
    (mem_neighborhood_iff D.grid.positive D.grid.divides hz he).mpr
      (D.foot_near (by rw [one_mul]; exact hd.le)),mem_cube_cornerOf D.grid.divides x⟩

set_option maxHeartbeats 900000 in
lemma planes_total (hL : 3 ≤ L) (h : G.DualSurface s r B π) (hi : 0 < π.weight I)
    (z : V .d3 L) (j : Fin Dim.d3.toNat) :
    ((planes .d3 (I ∪ B) (cube G.q z) j).card:ℝ) ≤ 324 := by
  let T := neighborhood .d3 G.q 1 (G.foot z)
  have hz : G.foot z ∈ corners .d3 L G.q := cornerOf_mem_corners _ _
  have hsub : cube G.q z ⊆ T.biUnion (cube G.q) := G.cover_shift z
  have ht : T.card ≤ 27 := neighborhood_card (d := .d3) (q := G.q) (r := 1) (G.foot z)
  have hn := (Finset.card_le_card ((planes_mono (I ∪ B) hsub j).trans
    (planes_biUnion_subset (I ∪ B) T (cube G.q) j))).trans Finset.card_biUnion_le
  have hm := Nat.cast_le (α := ℝ) |>.mpr hn
  rw [Nat.cast_sum] at hm
  refine hm.trans ((Finset.sum_le_sum (fun a ha => G.planes_centered hL h hi a
    (neighborhood_subset_corners G.grid.divides hz ha) j)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [show (T.card:ℝ) ≤ 27 by exact_mod_cast ht]

set_option maxHeartbeats 600000 in
theorem dual_area (hL : 3 ≤ L) (h : G.DualSurface s r B π) (hi : 0 < π.weight I) :
    ((boundary .d3 L (I ∪ B)).card:ℝ) ≤
      314928 * (G.collar s (G.M-1)).card * (G.q:ℝ)^2 := by
  have hl (z : V .d3 L) (hz : z ∈ corners .d3 L G.q)
      (hx : (cube G.q z ∩ rim .d3 (I ∪ B)).Nonempty) :
      z ∈ G.collar s (G.M-1) := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hx,hr⟩ := Finset.mem_inter.mp hx
    have hs := (h I hi).1 x (Finset.mem_union_left _ hr)
    have he := Whitney.eq_cornerOf_of_mem_cube G.grid.divides
      (Outside.siteCorner_mem_corners G.grid.positive x) (Outside.mem_cube_siteCorner G.grid.positive x)
    rwa [he,← Whitney.eq_cornerOf_of_mem_cube G.grid.divides hz hx] at hs
  have hb := card_boundary_le_surfaceCubes G.grid.positive
    (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) hL (G.planes_total hL h hi) hl
  norm_num [Dim.toNat] at hb
  exact hb

end ExactHubbard.Layout
