-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.ExteriorSupport
public import ExactHubbard.VectorHeat
import Mathlib

/-! # Separate the costs of the geometric and kinetic cutoffs -/

@[expose] public section
noncomputable section
namespace WeakExchange.Absorb.Heat
open WeakExchange.Exterior
open CellSurface Absorb HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open scoped BigOperators

variable {d : Dim} {L q M r l m : ℕ} [NeZero L] {R w A C₂ : ℝ}
  {ι : Type} [Fintype ι] {u : Sites d L → Kind} {f : Family ι d L}

lemma profile_hot (D : Grid d L q) (hr : 8 ≤ r)
    {π : Law (Region d L)}
    (hi : ∀ I, 0 < π.weight I → I ⊆ thicken d (2 * (q:ℝ)) (outerRegion d L q u r))
    (x : Sites d L) (hx : psiTildeHot q (hotCore d L q M R C₂ u f r) x ≠ 0) :
    Outside.extProfile π x = 1 := by
  have hxc := Whitney.cornerOf_mem_corners (q := q) x
  have hd : withinDist d L q u (r-5) (Whitney.cornerOf q x) := by
    by_contra hn
    exact hx (psiHot_eq_one_of_not_withinDist D.positive D.divides hr hxc hn
      (Whitney.mem_cube_cornerOf D.positive x)).2
  have hn (I) (hI : 0 < π.weight I) : x ∉ I := by
    intro h
    obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp (hi I hI h)
    exact (mem_outerRegion_iff D.positive D.divides u r y).mp hy
      (withinDist_mono (by omega : r-5+2 ≤ r) (withinDist_step
        (corners_near D (x := x) (y := y) (k := 2) (by exact_mod_cast hxy)) hd))
  have h1 : 1 ≤ Outside.extProfile π x ^ 2 := by
    rw [Outside.extProfile_sq]
    refine (π.mean_const 1).symm.le.trans (π.mean_le fun I hI => ?_)
    simp [hn I hI]
  nlinarith [Outside.extProfile_le_one π x, Outside.extProfile_nonneg π x]

lemma off_hot_constant (D : Grid d L q) {x y : Sites d L}
    (hx : x ∉ (hotZone d L q M R C₂ u f r).biUnion (cube q))
    (hd : torusMaxDist x y ≤ q) :
    let U := hotCore d L q M R C₂ u f r
    psiHot q U y = 1 ∧ psiTildeHot q U y = 0 := by
  apply psiHot_eq_one_outside_three D.positive D.divides
  intro Q hQ hmem
  have hc : Q ∈ corners d L q := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
  have hcx := Whitney.cornerOf_mem_corners (q := q) x
  have hcy := Whitney.cornerOf_mem_corners (q := q) y
  have hyQ := (mem_neighborhood_iff D.positive D.divides hc hcy).mp hmem
  have hxy := corners_near D (x := x) (y := y) (k := 1) (by simpa using hd)
  have := Whitney.torusMaxDist_triangle (Whitney.cornerOf q x) (Whitney.cornerOf q y) Q
  exact hx (Finset.mem_biUnion.mpr ⟨_,Finset.mem_biUnion.mpr
    ⟨Q,hQ,(mem_neighborhood_iff D.positive D.divides hc hcx).mpr (by omega)⟩,
      Whitney.mem_cube_cornerOf D.positive x⟩)

lemma support_split (D : Grid d L q) (hL : 2 ≤ L) (hw : 0 < w) (hR : 0 < R)
    {O : Region d L} {π : Law (Region d L)} (hs : SurfaceLaw d R w A q O π)
    {W : Window} (hst : W.stop ≤ q) (M r : ℕ) (C₂ : ℝ) (u : Sites d L → Kind) (f : Family ι d L) :
    let U := hotCore d L q M R C₂ u f r
    let S := collarBoundary d q O ∪ hotZone d L q M R C₂ u f r
    ∀ x, x ∉ S.biUnion (cube q) →
      (∀ y, (torusGraph d.toNat L).Adj x y →
        Outside.extProfile π y = Outside.extProfile π x ∧
        psiHot q U y = psiHot q U x ∧ psiTildeHot q U y = psiTildeHot q U x) ∧
      (∀ a : Fin d.toNat, ∀ t : ℕ, t < W.stop →
        Outside.extProfile π (x + Pi.single a (t : ZMod L)) = Outside.extProfile π x ∧
        Outside.extProfile π (x - Pi.single a (t : ZMod L)) = Outside.extProfile π x) := by
  intro U S x hx
  unfold S at hx
  rw [Finset.union_biUnion,Finset.mem_union,not_or] at hx
  have hc := fun {y} => profile_constant D hL hw hR hs (y := y) hx.1
  have hk := fun {y} => off_hot_constant D (y := y) hx.2
  constructor
  · intro y hxy
    have hd : torusMaxDist x y ≤ q := (Whitney.torusMaxDist_of_adj hxy).le.trans D.positive
    have h0 := hk (y := x) (by simp [Whitney.torusMaxDist_self])
    exact ⟨hc hd,(hk hd).1.trans h0.1.symm,(hk hd).2.trans h0.2.symm⟩
  · intro a t ht
    exact ⟨hc ((axis_dist x a t).1.trans (ht.le.trans hst)),
      hc ((axis_dist x a t).2.trans (ht.le.trans hst))⟩

end WeakExchange.Absorb.Heat
