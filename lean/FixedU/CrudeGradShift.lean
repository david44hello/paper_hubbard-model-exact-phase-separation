-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CrudeGradFar
public import FixedU.Crude55Prob
import Mathlib

/-!
# The layer next to the surface, estimated with the shift alone (`CrudeGradShift`)

If a site outside of the snapped surface has a distance of at most `m` from it, then one of its
coordinates is close to a plane of the shifted grid. This event does not depend on the partition.
So its probability for the shift can be taken first, and the mean over the partition afterwards.
-/

@[expose] public section
noncomputable section
namespace SquareTJ.CrudeGrad

open MeasureTheory
open WeakExchange CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.Crude55
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open scoped BigOperators

variable {L : ℕ} [NeZero L]

/-- One coordinate of `x` is within `m` of a plane of the shifted grid. -/
def nearPlane (q m : ℕ) (x : Sites .d2 L) (τ : ShiftDraw .d2 q) : Prop :=
  ∃ i : Fin Dim.d2.toNat, ∃ w ∈ cornerTorusGrid .d2 L q i,
    (x i + ((m : ℕ) : ZMod L) - (w + ((τ i).val : ZMod L))).val < 2 * m

open Classical in
/-- The probability of this event for the quartic shift. -/
lemma nearPlane_prob {q m : ℕ} (hq : 2 ≤ q) (hqL : q ∣ L) (hm : 1 ≤ m) (hmq : 8 * m ≤ q)
    (x : Sites .d2 L) :
    (shiftProdLaw (quarticShiftWeights_valid 2 hq)).mean
      (fun τ => if nearPlane q m x τ then (1 : ℝ) else 0) ≤ 24 * m / q := by
  have hq0 : 0 < q := by omega
  have hqL' : q ≤ L := Nat.le_of_dvd (NeZero.pos L) hqL
  have hw := quarticShiftWeights_valid 2 hq
  have hG := cornerTorusGrid_isTorusGrid .d2 hqL
  let E (i : Fin 2) (k : Fin q) : ℝ := if ∃ w ∈ cornerTorusGrid .d2 L q i,
    (x i + ((m : ℕ) : ZMod L) - (w + (k.val : ZMod L))).val < 2 * m then 1 else 0
  have hE (i : Fin 2) (k : Fin q) : 0 ≤ E i k := by
    simp only [E]; split_ifs <;> norm_num
  have hpt (τ : ShiftDraw .d2 q) :
      (if nearPlane q m x τ then (1 : ℝ) else 0) ≤ ∑ i : Fin 2, E i (τ i) := by
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => hE j (τ j))
        (Finset.mem_univ i))
      exact (ite_eq_left hi).symm
    · exact Finset.sum_nonneg fun i _ => hE i (τ i)
  refine ((shiftProdLaw hw).mean_le fun τ _ => hpt τ).trans ?_
  rw [(shiftProdLaw hw).mean_sum Finset.univ fun i τ => E i (τ i)]
  have hone (i : Fin 2) : (shiftProdLaw hw).mean (fun τ => E i (τ i)) ≤ 6 * 2 * m / q := by
    rw [shiftProdLaw_mean_coord hw i (E i)]
    exact shift_near_plane_prob_le hq0 hqL' hm (by omega : q ≤ 2 * q) hmq (hG i)
      (hw.nonneg i) (hw.le_bound i) (x i + ((m : ℕ) : ZMod L))
  refine (Finset.sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
  rw [Fin.sum_univ_two]
  ring

/-- A number close to `0` on the circle, shifted by `m`. -/
lemma val_shift_lt {m r : ℕ} (hrm : r < m) (hmL : 2 * m ≤ L) {u v : ZMod L}
    (h : CellSurface.coordDist u v ≤ r) : (u + ((m : ℕ) : ZMod L) - v).val < 2 * m := by
  unfold CellSurface.coordDist at h
  have hm0 : m < L := by omega
  rcases min_le_iff.mp h with h1 | h1
  · have e : u + ((m : ℕ) : ZMod L) - v = (((u - v).val + m : ℕ) : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have hv := ZMod.val_lt (u - v)
    have e : u + ((m : ℕ) : ZMod L) - v = ((m - (L - (u - v).val) : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      ring
    rw [e, ZMod.val_natCast_of_lt (by omega)]
    omega


def EdgePlanes (q T : ℕ) (O : Region .d2 L) : Prop :=
  ∀ y : Sites .d2 L, ∀ j : Fin Dim.d2.toNat,
    ¬ (y ∈ O ↔ y + Pi.single j 1 ∈ O) →
    ∃ z ∈ cornerTorusGrid .d2 L q j, y j + 1 = z - T ∨ y j + 1 = z + T

lemma edge_planes {q p l : ℕ} (hp : CellParams L p l) (hd : q ∣ L)
    {O : Region .d2 L} (hO : StripDomain q p l O) : ∃ T, EdgePlanes q T O := by
  let A := Geometry.cornerPlaneGrid Dim.d2.toNat L q
  have hq := Nat.pos_of_dvd_of_pos hd (NeZero.pos L)
  have hh : A.HasMinGap q := Geometry.cornerPlaneGrid_hasMinGap hq hd
  have core {G : Geometry.PlaneGrid Dim.d2.toNat L} {V : Region .d2 L} (h : G.IsBoxUnion V)
      (y : Sites .d2 L) (j : Fin Dim.d2.toNat) (hb : ¬ (y ∈ V ↔ y + Pi.single j 1 ∈ V)) :
      y j + 1 ∈ G.planes j := by
    exact Geometry.cut_mem_planes_of_boundary_bond h
      (show Geometry.CutsBond j (y j + 1) y (y + Pi.single j 1) from
        Or.inl ⟨rfl,by simp⟩) (by tauto)
  obtain ⟨S,hS,rfl|⟨T,hl,hT,rfl⟩⟩ := hO.2.2
  · refine ⟨0,fun y j hb => ⟨y j + 1,?_,by simp⟩⟩
    exact core (Geometry.cornerPlaneGrid_isBoxUnion .d2 hq hd hS) y j hb
  · refine ⟨T,fun y j hb => ?_⟩
    have h := Geometry.PlaneGrid.secondGrid_isBoxUnion_outerSet hh (hp.l_pos.trans hl) (by omega)
      (Geometry.cornerPlaneGrid_isBoxUnion .d2 hq hd hS)
    rcases Finset.mem_union.mp (core h y j hb) with h1|h1
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h1
      exact ⟨z,hz,Or.inl he.symm⟩
    · obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h1
      exact ⟨z,hz,Or.inr he.symm⟩

def nearOffset (T q m : ℕ) (x : Sites .d2 L) (t : ShiftDraw .d2 q) : Prop :=
  nearPlane (L := L) q m (fun j => x j + T) t ∨ nearPlane (L := L) q m (fun j => x j - T) t

open Classical in
lemma nearOffset_prob (T : ℕ) {q m : ℕ} (hq : 2 ≤ q) (hd : q ∣ L)
    (hm : 1 ≤ m) (hmq : 8*m ≤ q) (x : Sites .d2 L) :
    (shiftProdLaw (quarticShiftWeights_valid 2 hq)).mean
      (fun t => if nearOffset T q m x t then (1:ℝ) else 0) ≤ 48*m/q := by
  let π := shiftProdLaw (quarticShiftWeights_valid 2 hq)
  have h1 := nearPlane_prob hq hd hm hmq (L := L) (fun j => x j + T)
  have h2 := nearPlane_prob hq hd hm hmq (L := L) (fun j => x j - T)
  refine le_trans (π.mean_le (g := fun t =>
    (if nearPlane q m (show Sites .d2 L from fun j => x j + T) t then (1:ℝ) else 0) +
    (if nearPlane q m (show Sites .d2 L from fun j => x j - T) t then (1:ℝ) else 0)) ?_) ?_
  · intro t _
    unfold nearOffset
    split_ifs <;> first | norm_num | tauto
    all_goals tauto
  · rw [Law.mean_add]
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- A site near the snapped surface is near a plane of the shifted grid, for every partition. -/
theorem nearPlane_of_dist {q p l m : ℕ} (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : 2 ≤ L)
    (hqL : q ∣ L) {S_O : Finset (Sites .d2 L)} {T : ℕ} (hS : EdgePlanes q T S_O)
    (s : Draw L q p l) {x : Sites .d2 L}
    (hx : x ∉ surf p l S_O s)
    (hne : (surf p l S_O s).Nonempty)
    (hr : Whitney.torusDist (surf p l S_O s) x + 6 * l + 1 < m)
    (hmL : 2 * m ≤ L) : nearOffset T q m x s.1 := by
  set v : Sites .d2 L := shiftSite s.1
  obtain ⟨z, hz, hxz⟩ := Whitney.exists_mem_torusDist hne x
  obtain ⟨a, haO, haz⟩ := snappedBoundary_approx_in hp hz
  obtain ⟨b, hbO, hbx⟩ := snappedBoundary_approx_out hp h2l hx
  have hl1 := hp.l_pos
  have ha : a + v ∈ shiftRegion S_O v := mem_shiftRegion.mpr (by rwa [add_sub_cancel_right])
  have hb : b + v ∉ shiftRegion S_O v := fun h => hbO (by
    have := mem_shiftRegion.mp h
    rwa [add_sub_cancel_right] at this)
  -- a site of the rim of the shifted set close to `x`
  have hb' : b + v ∈ (shiftRegion S_O v)ᶜ := Finset.mem_compl.mpr hb
  have ha' : a + v ∉ (shiftRegion S_O v)ᶜ := fun h => Finset.mem_compl.mp h ha
  obtain ⟨w, hw, hbw⟩ := exists_mem_rim_le_torusMaxDist hL hb' ha'
  obtain ⟨e, he, hew⟩ := Finset.mem_image.mp hw
  obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
  obtain ⟨he1, he2⟩ := Finset.mem_product.mp hprod
  subst hew
  have t1 := CellSurface.torusMaxDist_triangle' x z (a + v)
  have t2 := CellSurface.torusMaxDist_triangle' (b + v) x (a + v)
  have t3 := CellSurface.torusMaxDist_triangle' x (b + v) e.1
  rw [CellSurface.torusMaxDist_comm' (b + v) x] at t2
  have haz' : torusMaxDist z (a + v) < 2 * l := haz
  have hbx' : torusMaxDist x (b + v) < 2 * l := hbx
  have hxe : torusMaxDist x e.1 ≤ Whitney.torusDist (surf p l S_O s) x + 6 * l := by omega
  -- a site `y` such that the bond from `y` to `y + e_j` leaves the shifted set
  have key (j : Fin Dim.d2.toNat) (y : Sites .d2 L)
      (hy : ¬ (y ∈ shiftRegion S_O v ↔ y + Pi.single j 1 ∈ shiftRegion S_O v))
      (hd : CellSurface.coordDist (x j) (y j + 1) ≤
        Whitney.torusDist (surf p l S_O s) x + 6 * l + 1) : nearOffset T q m x s.1 := by
    have hy' : ¬ (y - v ∈ S_O ↔ y - v + Pi.single j 1 ∈ S_O) := by
      rw [mem_shiftRegion, mem_shiftRegion] at hy
      rwa [show y - v + Pi.single j 1 = y + Pi.single j 1 - v by abel]
    obtain ⟨w,hw,he⟩ := hS (y-v) j hy'
    have hclose : (x j + (m : ZMod L) - (y j + 1)).val < 2*m :=
      val_shift_lt (by omega) hmL hd
    change y j - ((s.1 j).val : ZMod L) + 1 = w - T ∨
      y j - ((s.1 j).val : ZMod L) + 1 = w + T at he
    rcases he with he|he
    · refine Or.inl ⟨j,w,hw,?_⟩
      have heq : x j + T + (m:ZMod L) - (w + ((s.1 j).val:ZMod L)) =
          x j + (m:ZMod L) - (y j + 1) := by linear_combination he
      rw [heq]; exact hclose
    · refine Or.inr ⟨j,w,hw,?_⟩
      have heq : x j - T + (m:ZMod L) - (w + ((s.1 j).val:ZMod L)) =
          x j + (m:ZMod L) - (y j + 1) := by linear_combination he
      rw [heq]; exact hclose
  have he1' : e.1 ∉ shiftRegion S_O v := Finset.mem_compl.mp he1
  have he2' : e.2 ∈ shiftRegion S_O v := by
    by_contra h
    exact Finset.mem_compl.mp he2 (Finset.mem_compl.mpr h)
  have hcoord (j : Fin Dim.d2.toNat) : CellSurface.coordDist (x j) (e.1 j) ≤
      Whitney.torusDist (surf p l S_O s) x + 6 * l :=
    (CellSurface.coordDist_le_torusMaxDist x e.1 j).trans hxe
  obtain ⟨-, j, hj | hj⟩ := hadj
  · refine key j e.1 (fun h => he1' (h.mpr (by rw [← hj]; exact he2'))) ?_
    have h1 := CellSurface.coordDist_triangle (x j) (e.1 j) (e.1 j + 1)
    have h2 : CellSurface.coordDist (e.1 j) (e.1 j + 1) ≤ 1 := by
      have h3 := NearSurface.coordDist_add_nat_le (e.1 j) 1
      rw [Nat.cast_one] at h3
      exact h3
    have h4 := hcoord j
    omega
  · refine key j e.2 (fun h => he1' (by rw [hj]; exact h.mp he2')) ?_
    have h1 : e.2 j + 1 = e.1 j := by
      rw [hj]; simp
    rw [h1]
    have h4 := hcoord j
    omega

end SquareTJ.CrudeGrad
