-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Origins
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {i j : ℕ} {a b x : V d L}

lemma above {x : V d L} (hi : i ≤ G.k) (ha : a ∈ G.centers i) (hx : x ∈ G.baseSet i a) :
    cornerOf d L (G.sideAt i) x = a := by
  rw [G.corners_eq hi ha] at hx
  exact ((mem_subCorners_iff (G.level_fits hi) ha).mp hx).2

lemma below {x : V d L} (hi : i ≤ G.k) (hx : x ∈ G.centers 0) :
    x ∈ G.baseSet i (cornerOf d L (G.sideAt i) x) := by
  rw [G.corners_eq hi (cornerOf_mem_corners _ _)]
  rw [G.centers_zero] at hx
  exact (mem_subCorners_iff (G.level_fits hi) (cornerOf_mem_corners _ _)).mpr ⟨hx,rfl⟩

lemma upward (hs : G.reached s) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hx : x ∈ G.baseSet i a) (hp : G.tag s i a ≠ .none)
    (hij : i ≤ j) (hj : j ≤ G.k) (hb : b ∈ G.centers j) (hy : x ∈ G.baseSet j b) :
    G.tag s j b ≠ .none ∧ (i < j → G.expanded s j b) := by
  induction j, hij using Nat.le_induction generalizing b with
  | base =>
    have he := (G.above hi hb hy).symm.trans (G.above hi ha hx)
    exact ⟨he.symm ▸ hp,by omega⟩
  | succ j hij ih =>
    let z := cornerOf d L (G.sideAt j) x
    have hz : z ∈ G.centers j := cornerOf_mem_corners _ _
    have hz' : x ∈ G.baseSet j z := G.below (by omega) (G.included hi ha hx)
    have hu := (ih (by omega) hz hz').1
    have hc : z ∈ cube (G.sideAt (j+1)) b := by
      rw [← cornerOf_eq_iff (G.level_fits hj) z hb]
      exact (cornerOf_idem (G.level_dvd j.le_succ) (G.level_fits hj) x).trans (G.above hj hb hy)
    have he : G.expanded s (j+1) b := ⟨by omega,z,hz,hc,hu⟩
    obtain ⟨t,_,ht,hn,_⟩ := G.opening hs hj hb he
    have hread := (G.event hn).2.2.2.1
    rw [G.extend_tag ht hread]
    exact ⟨hread,fun _ => he⟩

lemma unique_tip (hs : G.reached s) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hx : x ∈ G.baseSet i a) (hp : G.tag s i a ≠ .none) (hn : ¬G.expanded s i a)
    (hj : j ≤ G.k) (hb : b ∈ G.centers j) (hy : x ∈ G.baseSet j b)
    (hp' : G.tag s j b ≠ .none) (hn' : ¬G.expanded s j b) : i = j ∧ a = b := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact (hn' ((G.upward hs hi ha hx hp h.le hj hb hy).2 h)).elim
  · exact ⟨rfl,(G.above hi ha hx).symm.trans (G.above hi hb hy)⟩
  · exact (hn ((G.upward hs hj hb hy hp' h.le hi ha hx).2 h)).elim

def markKind (m : Mark) : Kind :=
  if m = .full then .full else if m = .low then .void else .low

lemma inherited_kind (hs : G.reached s) (hi : i ≤ G.k)
    (ha : a ∈ G.centers i) (hx : x ∈ G.baseSet i a)
    (hp : G.tag s i a ≠ .none) (hn : ¬G.expanded s i a) :
    G.kind s x = markKind (G.tag s i a) := by
  have he (m : Mark) (hm : m ≠ .none) : G.inherits s x m ↔ G.tag s i a = m := by
    constructor
    · rintro ⟨j,hj,b,hb,hy,hn',ht⟩
      obtain ⟨rfl,rfl⟩ := G.unique_tip hs hi ha hx hp hn hj hb hy (by rw [ht]; exact hm) hn'
      exact ht
    · exact fun ht => ⟨i,hi,a,ha,hx,hn,ht⟩
  simp only [kind,he .full (by decide),he .low (by decide),markKind]

lemma find_tip (hs : G.reached s) (hx : x ∈ G.centers 0) :
    ∃ i ≤ G.k, ∃ a ∈ G.centers i, x ∈ G.baseSet i a ∧ G.tag s i a ≠ .none ∧
      ¬G.expanded s i a := by
  let p (i : ℕ) := ∃ a ∈ G.centers i, x ∈ G.baseSet i a ∧ G.tag s i a ≠ .none
  have ht : p G.k := ⟨_,cornerOf_mem_corners _ _,G.below le_rfl hx,
    G.top_read hs (cornerOf_mem_corners _ _)⟩
  have hp : ∃ i, p i := ⟨G.k,ht⟩
  let i := Nat.find hp
  have hi : i ≤ G.k := Nat.find_min' hp ht
  obtain ⟨a,ha,hx',hn⟩ := Nat.find_spec hp
  refine ⟨i,hi,a,ha,hx',hn,?_⟩
  intro he
  have hpos : 0 < i := he.1
  obtain ⟨_,_,_,_,hall⟩ := G.opening hs hi ha he
  let b := cornerOf d L (G.sideAt (i-1)) x
  have hb : b ∈ G.centers (i-1) := cornerOf_mem_corners _ _
  have hc : b ∈ cube (G.sideAt i) a := by
    rw [← cornerOf_eq_iff (G.level_fits hi) b ha]
    exact (cornerOf_idem (G.level_dvd (Nat.sub_le i 1)) (G.level_fits hi) x).trans
      (G.above hi ha hx')
  exact Nat.find_min hp (show i-1 < i by omega)
    ⟨b,hb,G.below (by omega) hx,hall _ (Finset.mem_inter.mpr ⟨hb,hc⟩)⟩

end ExactHubbard.Layout
