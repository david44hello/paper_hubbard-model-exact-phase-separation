-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NearBuffer
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb Join Leaf
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {k : Kind}
  {a x : V d L} {r : ℕ}

def phase (s : G.Record) (k : Kind) (a : V d L) : Kind :=
  if G.kind s a = k then .full else .void

lemma rich_phase (s : G.Record) (k : Kind) (a : V d L) :
    (G.phase s k a).rich ↔ G.kind s a = k := by
  unfold phase Kind.rich; split <;> simp_all

abbrev closeToEdge (s : G.Record) (k : Kind) (r : ℕ) (a : V d L) :=
  withinDist d L G.q (G.phase s k) r a

abbrev core (s : G.Record) (k : Kind) (r : ℕ) :=
  outerCorners d L G.q (G.phase s k) r

abbrev inside (s : G.Record) (k : Kind) (r : ℕ) :=
  outerRegion d L G.q (G.phase s k) r

lemma centers_core (s : G.Record) (k : Kind) (r : ℕ) :
    G.core s k r ⊆ G.centers 0 := by
  rw [G.centers_zero]
  exact Finset.filter_subset _ _

lemma union_inside (s : G.Record) (k : Kind) (r : ℕ) :
    UnionGrid (d := d) G.q (G.inside s k r) :=
  ⟨_,Finset.filter_subset _ _,rfl⟩

lemma core_kind (ha : a ∈ G.centers 0) (h : ¬ G.closeToEdge s k r a) :
    G.kind s a = k := by
  rw [G.centers_zero] at ha
  exact (G.rich_phase s k a).mp (by
    by_contra hn
    exact h (withinDist_mono (Nat.zero_le _) ((withinDist_zero_iff ha).mpr hn)))

lemma shift_step (t : Draw d G.q) (x : V d L) :
    torusMaxDist (G.foot x) (G.foot (x - CellSurface.shiftSite t)) ≤ 1*G.q := by
  apply G.foot_near
  let v : V d L := CellSurface.shiftSite t
  have h0 : torusMaxDist x (x-v) = torusMaxDist v 0 := by
    simpa only [sub_sub_cancel,sub_self] using (Whitney.torusMaxDist_sub_right x (x-v) (x-v)).symm
  rw [h0,one_mul,Whitney.torusMaxDist_eq_sup_coordDist]
  refine Finset.sup_le fun i _ => ?_
  unfold Whitney.coordDist
  simp only [Pi.zero_apply,sub_zero,v,CellSurface.shiftSite]
  exact (min_le_left _ _).trans ((ZMod.val_natCast L (t i).val).le.trans
    ((Nat.mod_le _ _).trans (t i).isLt.le))

lemma shifted_inside (t : Draw d G.q) (x : V d L) (s : G.Record) (k : Kind) (r : ℕ) :
    x ∈ shift (d := d) (G.inside s k r) t ↔
      ¬ G.closeToEdge s k r (G.foot (x - CellSurface.shiftSite t)) := by
  change x ∈ CellSurface.shiftRegion (G.inside s k r) (CellSurface.shiftSite t) ↔ _
  rw [CellSurface.mem_shiftRegion]
  exact mem_outerRegion_iff G.grid.positive G.grid.divides _ _ _

lemma shift_core (t : Draw d G.q) (h : ¬ G.closeToEdge s k (r+1) (G.foot x)) :
    x ∈ shift (d := d) (G.inside s k r) t := by
  rw [G.shifted_inside]
  exact not_withinDist_step (by rw [torusMaxDist_comm]; exact G.shift_step t x) h

lemma shift_away (t : Draw d G.q) (h : x ∈ shift (d := d) (G.inside s k (r+1)) t) :
    ¬ G.closeToEdge s k r (G.foot x) :=
  not_withinDist_step (G.shift_step t x) ((G.shifted_inside t x s k (r+1)).mp h)

lemma inner_zero (t : Draw d G.q) (h : x ∉ shift (d := d) (G.inside s k r) t) :
    G.fraction (G.core s k (r+2)) x = 0 := by
  by_contra hn
  obtain ⟨a,ha,hd⟩ := G.fraction_support (G.centers_core _ _ _) hn
  have h₁ := not_withinDist_step (r := r+1) (k := 1) (by simpa using hd :
    torusMaxDist (G.foot x) a ≤ 1*G.q) (Finset.mem_filter.mp ha).2
  exact h (G.shift_core t h₁)

lemma inner_one (h : ¬ G.closeToEdge s k (r+3) (G.foot x)) :
    G.fraction (G.core s k (r+2)) x = 1 := by
  refine G.fraction_one (G.centers_core _ _ _) fun a ha hχ => ?_
  rw [G.centers_zero] at ha
  refine Finset.mem_filter.mpr ⟨ha,not_withinDist_step (r := r+2) (k := 1) ?_ h⟩
  rw [one_mul]
  exact G.chi_step (by rwa [G.centers_zero]) hχ

end ExactHubbard.Layout
