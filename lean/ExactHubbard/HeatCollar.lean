-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ActiveWeight
public import ExactHubbard.HeatGain
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record} {T : Region d L}
    {U b c₅ : ℝ} {a : V d L} {g : TJConf (V d L) → ℝ} {ψ : Vec d L}
    {P : Recorded d L n} {f : Ensemble d L}
variable {R C₂ : ℝ}

lemma cleared_vacant (hu : 0 < U) (t : Draw d G.q)
    (hP : (G.cleared s t hu f).RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    {A : Region d L} (ha : A ⊆ G.lowSide s t) :
    kinetic d A (projectedFamily (numbered P) g) = 0 := by
  rw [← kinetic_register]
  apply Finset.sum_eq_zero
  intro i _
  exact (empty_internal (d := d) (F := (numbered P).waves g i) (B := A)
    (fun x hx => site_weight_zero hP hg (G.cleared_empty hu s t f x (ha hx)) i)).1

lemma deep_five (ha : a ∈ corners d L G.q) (hk : G.kind s a = .void)
    (hc : a ∉ G.collar s 13) (t : Draw d G.q) :
    Absorb.fiveCube d L G.q a ⊆ G.lowSide s t := by
  have hn := G.away_core (by rwa [G.centers_zero]) hk hc
  intro x hx
  obtain ⟨z,hz,hx⟩ := Finset.mem_biUnion.mp hx
  have hzc := neighborhood_subset_corners G.grid.divides ha hz
  have he : G.foot x = z := (cornerOf_eq_iff G.grid.divides x hzc).mpr hx
  apply G.shift_core (k := .void) (s := s) (r := 10) t
  rw [he]
  exact not_withinDist_step ((mem_neighborhood_iff G.grid.positive G.grid.divides ha hzc).mp hz) hn

lemma hot_near (hu : 0 < U) (t : Draw d G.q)
    (hP : (G.cleared s t hu f).RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hR : 0 < R) (hC : 0 < C₂) :
    Heat.hotCubesAt d L G.q G.M R C₂ (G.phase s .full) (projectedFamily (numbered P) g) r ⊆
      G.collar s (max (r-8) 13) := by
  intro z hz
  obtain ⟨hz,hd⟩ := Finset.mem_filter.mp hz
  obtain ⟨hc,_,hhot⟩ := Finset.mem_filter.mp hz
  have hcz : z ∈ G.centers 0 := by rwa [G.centers_zero]
  by_contra hn
  rcases G.kind_mem s z with hfull|hv|hm
  · exact G.away_core hcz hfull hn (withinDist_mono (le_max_left _ _) hd)
  · have h0 := G.cleared_vacant hu t hP hg (G.deep_five hc hv
      (fun h => hn (G.collar_mono s (le_max_right _ _) h)) t)
    rw [Heat.fiveEnergy,h0,mul_zero,projected_unit (d := d) (g := g) hg.sq_one] at hhot
    have hq := G.grid.positive
    exact (not_lt_of_ge hhot) (by positivity)
  exact hn (Finset.mem_filter.mpr ⟨hcz,z,Finset.mem_filter.mpr ⟨hcz,Or.inl hm⟩,by
    rw [Whitney.torusMaxDist_self]; omega⟩)

lemma hot_zone_near (hu : 0 < U) (t : Draw d G.q)
    (hP : (G.cleared s t hu f).RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (hR : 0 < R) (hC : 0 < C₂) (hr : 10 ≤ r) (hM : r+10 ≤ G.M) :
    Heat.hotZone d L G.q G.M R C₂ (G.phase s .full) (projectedFamily (numbered P) g) r ⊆
      G.collar s (G.M-1) := by
  intro a ha
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp ha
  have hzc := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1
  have hac := neighborhood_subset_corners G.grid.divides hzc ha
  exact G.collar_step (by rwa [G.centers_zero]) (G.hot_near hu t hP hg hR hC hz)
    ((mem_neighborhood_iff G.grid.positive G.grid.divides hzc hac).mp ha) (by omega)

lemma surface_zone_near (s : G.Record) (hr : 10 ≤ r) (hM : r+10 ≤ G.M) :
    G.boundarySet s r ⊆ G.collar s (G.M-1) := by
  intro a ha
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp ha
  have hc := (Finset.mem_filter.mp hz).1
  have hac := neighborhood_subset_corners G.grid.divides hc ha
  have hh := (Finset.mem_filter.mp (G.surface_band s .full (by omega : 3 ≤ r) hz)).1
  exact G.collar_step (by rwa [G.centers_zero]) hh
    ((mem_neighborhood_iff G.grid.positive G.grid.divides hc hac).mp ha) (by omega)

lemma collar_corners (s : G.Record) (r : ℕ) :
    G.collar s r ⊆ corners d L G.q := by
  rw [← G.centers_zero]
  exact Finset.filter_subset _ _

end ExactHubbard.Layout
