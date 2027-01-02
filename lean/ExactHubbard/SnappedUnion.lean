-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubicBracket
public import ExactHubbard.LowGeometry
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore Absorb CellSurface
variable {L r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {I : Region d L}
    {R w : ℝ} {π : Law (Region d L)}

lemma crossing_iff (x : V d L) (A : Region d L) :
    x ∈ rim d A ∪ rim d Aᶜ ↔
      ∃ y, (torusGraph d.toNat L).Adj x y ∧ ¬ (x ∈ A ↔ y ∈ A) := by
  simp only [Finset.mem_union,rim,boundary,Finset.mem_image,Prod.exists,
    Finset.mem_filter,Finset.mem_product,Finset.mem_compl,not_not]
  grind

lemma two_rims (hr : 10 ≤ r) (t : Draw d G.q)
    (hw : 0 < w) (hR : 0 < R)
    (h : SurfaceLaw d R w 10 G.q (G.dense s r) π) (hi : 0 < π.weight I)
    (x : V d L) (hx : x ∈ rim d (I ∪ G.lowSide s t) ∪ rim d (I ∪ G.lowSide s t)ᶜ) :
    Outside.siteCorner G.q x ∈ G.collar s (r+3) := by
  rw [Whitney.eq_cornerOf_of_mem_cube G.grid.divides
    (Outside.siteCorner_mem_corners G.grid.positive x) (Outside.mem_cube_siteCorner G.grid.positive x)]
  obtain ⟨y,hxy,hh⟩ := (crossing_iff x _).mp hx
  by_cases he : x ∈ I ↔ y ∈ I
  · have hb : x ∈ rim d (G.lowSide s t) ∪ rim d (G.lowSide s t)ᶜ :=
      (crossing_iff x _).mpr ⟨y,hxy,fun hv => hh (by simp only [Finset.mem_union,he,hv])⟩
    have hs := Low.strip_subset_surfaceCubes (d := d) G.grid.positive
      (show (0:ℝ) ≤ G.q from Nat.cast_nonneg _) (G.sparse s) t
    obtain ⟨z,hz,hxz⟩ := Finset.mem_biUnion.mp (hs (Crude.self_subset_thicken le_rfl _ hb))
    rw [← Whitney.eq_cornerOf_of_mem_cube G.grid.divides (Finset.mem_filter.mp hz).1 hxz]
    exact G.collar_mono s (by omega : 10+3 ≤ r+3)
      (Finset.mem_filter.mp (G.surface_band s .void (by decide : 3 ≤ 10) hz)).1
  have hz := Exterior.rim_corner G.grid hw hR h hi ((crossing_iff x I).mpr ⟨y,hxy,he⟩)
  exact (Finset.mem_filter.mp (G.surface_band s .full (by omega : 3 ≤ r) hz)).1

omit [NeZero L] in
lemma planes_union (A B Y : Region d L) (j : Fin d.toNat) :
    planes d (A ∪ B) Y j ⊆ planes d A Y j ∪ planes d B Y j := by
  intro c hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨hx,hn⟩ := Finset.mem_filter.mp hx
  by_cases h : x ∈ A ↔ x + Pi.single j 1 ∈ A
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,
      Finset.mem_filter.mpr ⟨hx,fun h' => hn (by simp only [Finset.mem_union,h,h'])⟩,rfl⟩)
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩)

lemma two_planes (t : Draw d G.q)
    (h : SurfaceLaw d R w 10 G.q (G.dense s r) π) (hi : 0 < π.weight I)
    (z : V d L) (j : Fin d.toNat) :
    ((planes d (I ∪ G.lowSide s t) (cube G.q z) j).card : ℝ) ≤ 11 := by
  have hd := G.grid.divides
  let v : V d L := shiftSite t
  have hg := shiftGrid_isTorusGrid (cornerTorusGrid_isTorusGrid d hd) v
  have ho := shiftGrid_isGridUnion (cornerTorusGrid_isGridUnion d hd
    (show G.core s .void 10 ⊆ corners d L G.q from Finset.filter_subset _ _)) v
  have hb : (planes d (G.lowSide s t) (cube G.q z) j).card ≤ 1 :=
    card_planes_le_of_gridUnion hg G.grid.positive (by omega) ho z j
  have ha : (planes d I (cube G.q z) j).card ≤ 10 := by exact_mod_cast (h.1 I hi).2.2.1 z j
  have hc := (Finset.card_le_card (planes_union I (G.lowSide s t) (cube G.q z) j)).trans
    (Finset.card_union_le _ _)
  exact_mod_cast hc.trans (Nat.add_le_add ha hb)

theorem snapped_union (G : Layout .d3 L) {s : G.Record} {p l : ℕ}
    (hq : 2 ≤ G.q) (hp : CellParams L p l) (hl : 8*l ≤ G.q)
    (hw : 0 < w) (hR : 0 < R) (hcoll : 10*w*R + 6*(l:ℝ) ≤ G.q)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (t : Draw .d3 G.q) :
    G.DualSurface s r (G.lowSide s t) (Exterior.law hq p l (G.dense s r)) := by
  have hs := Exterior.shape G.grid hp hl hcoll (G.phase s .full) r
  intro I hi
  exact ⟨fun x hx => G.collar_mono s (by omega : r+3 ≤ G.M-1)
    (G.two_rims hr t hw hR hs hi x hx),
    fun z _ j => (G.two_planes t hs hi z j).trans (by norm_num)⟩

end ExactHubbard.Layout
