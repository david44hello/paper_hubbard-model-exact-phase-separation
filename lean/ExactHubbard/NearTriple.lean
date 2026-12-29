-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Branches
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- A base center within one block side of a base center in the block
belongs to its triple, including when the block wraps around the torus. -/
lemma near_triple {i : ℕ} (hi : i ≤ G.k) {a x y : V d L}
    (ha : a ∈ G.centers i) (hx : x ∈ G.baseSet i a) (hy : y ∈ G.centers 0)
    (hd : torusMaxDist y x ≤ G.sideAt i) : y ∈ G.triple i a := by
  have hxc := G.included hi ha hx
  rw [G.centers_zero] at hxc hy
  obtain ⟨w,hw,hyw⟩ := near_offset (r := G.mult i) G.grid.positive G.grid.divides hy hxc hd
  rcases Finset.mem_image.mp hx with ⟨v,hv,rfl⟩
  rw [mem_latBox_zero] at hv
  rw [← stepBy_add] at hyw
  have hsplit (c : Fin d.toNat) :
      ∃ u r : ℤ, (-1 ≤ u ∧ u ≤ 1) ∧ (0 ≤ r ∧ r < (G.mult i : ℤ)) ∧
        v c + w c = (G.mult i : ℤ) * u + r := by
    have hvc := hv c
    have hwc := hw c
    by_cases hn : v c + w c < 0
    · exact ⟨-1,v c + w c + (G.mult i : ℤ),by decide,⟨by omega,by omega⟩,by ring⟩
    by_cases hl : v c + w c < (G.mult i : ℤ)
    · exact ⟨0,v c + w c,by decide,⟨by omega,hl⟩,by ring⟩
    exact ⟨1,v c + w c - (G.mult i : ℤ),by decide,⟨by omega,by omega⟩,by ring⟩
  choose u r hu hr he using hsplit
  let b := stepBy (G.sideAt i) a u
  have hb : b ∈ G.front i a := by
    rw [front,Finset.mem_filter]
    refine ⟨step_corner (G.level_fits hi) ha u,?_⟩
    simpa [near,b] using step_distance (q := G.sideAt i) (r := 1) a hu
  rw [triple,Finset.mem_biUnion]
  refine ⟨b,hb,?_⟩
  rw [baseSet,gridBox,Finset.mem_image]
  refine ⟨r,mem_latBox_zero.mpr hr,?_⟩
  rw [hyw]
  funext c
  simp only [b,stepBy,sideAt,Pi.add_apply]
  rw [he c]
  push_cast
  ring

/-- A block meeting the triple of a block at the same or a higher level
is contained in that triple. -/
lemma triple_sub {j i : ℕ} (hji : j ≤ i) (hi : i ≤ G.k) {a z y : V d L}
    (hz : z ∈ G.centers j) (hy : y ∈ G.baseSet j z) (ht : y ∈ G.triple i a) :
    G.baseSet j z ⊆ G.triple i a := by
  rw [triple] at ht ⊢
  obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp ht
  have hbc : b ∈ G.centers i := (Finset.mem_filter.mp hb).1
  have hsub := G.nested_of_meet hji hi hz hbc hy hyb
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨b,hb,hsub hx⟩

end Layout

end ExactHubbard
