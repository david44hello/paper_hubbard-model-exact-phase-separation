-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SparseEnergy
public import WeakExchange.ExteriorShape
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Absorb Join Leaf Restore
variable {L r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {I : SetOfSites d L}
    {x : V d L}

abbrev dense (s : G.Record) (r : ℕ) := G.inside s .full r

def NearDense (s : G.Record) (r : ℕ) (I : SetOfSites d L) : Prop :=
  I ⊆ thicken d (2 * (G.q:ℝ)) (G.dense s r) ∧
  Iᶜ ⊆ thicken d (2 * (G.q:ℝ)) (G.dense s r)ᶜ

theorem near_snapped {p l : ℕ} (hp : CellSurface.CellParams L p l) (hlq : 8*l ≤ G.q)
    {hq : 2 ≤ G.q} (h : 0 < (Exterior.law hq p l (G.dense s r)).weight I) :
    G.NearDense s r I :=
  Exterior.snapped_loc hp hlq (Nat.le_of_dvd (NeZero.pos L) G.grid.divides) h

lemma far_from_sparse (hi : G.NearDense s r I) (hr : 10 ≤ r)
    (hx : x ∈ I) {y : V d L} (hy : torusMaxDist x y ≤ 8*G.q) :
    G.kind s (G.foot y) = .full := by
  obtain ⟨_,z,hz,hd⟩ := Finset.mem_filter.mp (hi.1 hx)
  have hn := (mem_outerRegion_iff G.grid.positive G.grid.divides (G.phase s .full) r z).mp hz
  have hd' : torusMaxDist x z ≤ 2*G.q := by exact_mod_cast hd
  have ht : torusMaxDist y z ≤ r*G.q := by
    have hv := Whitney.torusMaxDist_triangle y x z
    rw [torusMaxDist_comm y x] at hv
    exact hv.trans (by
      apply le_trans _ (Nat.mul_le_mul_right G.q hr)
      omega)
  apply G.core_kind (G.foot_center y) (r := 0)
  intro h
  apply hn
  have ht' := withinDist_step (G.foot_near ht) h
  rw [zero_add] at ht'
  exact ht'

lemma dense_gap (hi : G.NearDense s r I) (hr : 10 ≤ r) (t : Draw d G.q) :
    Gap (d := d) I (G.lowSide s t) := by
  have he (x) (hx : x ∈ I) (y) (hy : y ∈ G.lowSide s t) :
      ¬ torusMaxDist x y ≤ 8*G.q := by
    intro hd
    have hfull := G.far_from_sparse hi hr hx hd
    have hvoid := G.core_kind (G.foot_center y) (G.shift_away (r := 9) (k := .void) (s := s) t hy)
    rw [hfull] at hvoid
    contradiction
  refine ⟨Finset.disjoint_left.mpr fun x hx hy => he x hx x hy (by
    rw [Whitney.torusMaxDist_self]; omega),fun x hx y hy hadj => he x hx y hy ?_⟩
  rw [Whitney.torusMaxDist_of_adj hadj]
  have := G.grid.positive
  omega

lemma complement_collar (hi : G.NearDense s r I) (hr : 10 ≤ r) (t : Draw d G.q)
    (hx : x ∈ (I ∪ G.lowSide s t)ᶜ) :
    G.foot x ∈ G.collar s (r+2) := by
  have hn := not_or.mp (mt Finset.mem_union.mpr (Finset.mem_compl.mp hx))
  have hc := G.foot_center x
  by_contra ha
  rcases G.kind_mem s (G.foot x) with hf|hv|hm
  · have h := G.away_core hc hf ha
    obtain ⟨_,y,hy,hd⟩ := Finset.mem_filter.mp (hi.2 (Finset.mem_compl.mpr hn.1))
    have hn' := Finset.mem_compl.mp hy
    rw [dense,inside,mem_outerRegion_iff G.grid.positive G.grid.divides] at hn'
    have hxy : torusMaxDist y x ≤ 2 * G.q := by rw [torusMaxDist_comm]; exact_mod_cast hd
    exact h (withinDist_step (G.foot_near hxy) (of_not_not hn'))
  · exact hn.2 (G.shift_core (k := .void) (r := 10) (s := s) t
      (G.away_core hc hv (fun h => ha (G.collar_mono s (by omega) h))))
  · exact ha (Finset.mem_filter.mpr ⟨hc,G.foot x,Finset.mem_filter.mpr ⟨hc,Or.inl hm⟩,by
      rw [Whitney.torusMaxDist_self]; omega⟩)

end ExactHubbard.Layout
