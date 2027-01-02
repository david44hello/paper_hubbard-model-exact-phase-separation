-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PhaseRegion
public import ExactHubbard.KindPath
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

lemma away_core (ha : a ∈ G.centers 0) (hk : G.kind s a = k) (hn : a ∉ G.collar s r) :
    ¬ G.closeToEdge s k r a := by
  rintro ⟨y,hy,hy',hd⟩
  apply hy'
  rw [G.rich_phase]
  exact (G.same_kind_away ha (by rwa [G.centers_zero]) hn (by rwa [torusMaxDist_comm])).trans hk

def band (s : G.Record) (k : Kind) (r : ℕ) :=
  (G.collar s r).filter fun a => G.kind s a = k

lemma band_centers (s : G.Record) (k : Kind) (r : ℕ) :
    G.band s k r ⊆ G.centers 0 :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

lemma in_band (ha : a ∈ G.centers 0) (hk : G.kind s a = k) (h : G.closeToEdge s k r a) :
    a ∈ G.band s k r :=
  Finset.mem_filter.mpr ⟨of_not_not fun hn => G.away_core ha hk hn h,hk⟩

lemma surface_band (s : G.Record) (k : Kind) {r : ℕ} (hr : 3 ≤ r) :
    surfaceCubes d G.q (G.inside s k r) ⊆ G.band s k (r+3) := by
  intro a ha
  have hc : a ∈ G.centers 0 := by rw [G.centers_zero]; exact (Finset.mem_filter.mp ha).1
  obtain ⟨h₁,h₂⟩ := surfaceCubes_outerRegion_dist G.grid.positive G.grid.divides
    (G.phase s k) hr ha
  exact G.in_band hc (G.core_kind hc h₂) h₁

lemma surface_card (s : G.Record) (k : Kind) {r : ℕ} (hr : 3 ≤ r) :
    (surfaceCubes d G.q (G.inside s k r)).card ≤ (G.collar s (r+3)).card :=
  Finset.card_le_card ((G.surface_band s k hr).trans (Finset.filter_subset _ _))

lemma band_support (h : G.closeToEdge s k r (G.foot x))
    (hn : ¬ G.closeToEdge s k 1 (G.foot x)) :
    G.fraction (G.band s k (r+1)) x = 1 := by
  refine G.fraction_one (G.band_centers s k _) fun a ha hχ => ?_
  have hd : torusMaxDist a (G.foot x) ≤ 1*G.q := by simpa using G.chi_step ha hχ
  have h₁ : ¬ G.closeToEdge s k 0 a := not_withinDist_step (r := 0) (k := 1) hd hn
  exact G.in_band ha (G.core_kind ha h₁)
    (withinDist_step (by rwa [torusMaxDist_comm] : torusMaxDist (G.foot x) a ≤ 1*G.q) h)

lemma surface_support (s : G.Record) (k : Kind) {r : ℕ} (hr : 4 ≤ r)
    (hx : x ∈ surface (d := d) G.q (G.inside s k r)) :
    G.fraction (G.band s k (r+4)) x = 1 := by
  have hz : G.foot x ∈ surfaceCubes d G.q (G.inside s k r) :=
    (G.mem_sites_iff (by rw [G.centers_zero]; exact Finset.filter_subset _ _) x).mp hx
  obtain ⟨h₁,h₂⟩ := surfaceCubes_outerRegion_dist G.grid.positive G.grid.divides
    (G.phase s k) (by omega : 3 ≤ r) hz
  exact G.band_support h₁ (fun h => h₂ (withinDist_mono (by omega : 1 ≤ r-3) h))

lemma shift_remainder (t : Draw d G.q) (hr : 2 ≤ r)
    (hx : x ∈ shift (d := d) (G.inside s k r) t)
    (hne : G.fraction (G.core s k (r+2)) x ≠ 1) :
    G.fraction (G.band s k (r+4)) x = 1 := by
  have h₁ : G.closeToEdge s k (r+3) (G.foot x) := of_not_not fun hn => hne (G.inner_one hn)
  have h₂ := (G.shifted_inside t x s k r).mp hx
  exact G.band_support h₁ (fun h => h₂ (withinDist_mono hr (withinDist_step (G.shift_step t x) h)))

end ExactHubbard.Layout
