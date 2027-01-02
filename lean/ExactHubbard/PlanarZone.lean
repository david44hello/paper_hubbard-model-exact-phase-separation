-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SnappedUnion
public import ExactHubbard.HeatInvariant
public import ExactHubbard.PlanarSum
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V d L) → ℝ}
    {ψ : Vec d L} {P : Recorded d L n} {f : Ensemble d L}

def earning (s : G.Record) (r : ℕ) (R C₂ : ℝ) (F : Heat.Family (Fin n) d L) :=
  (corners d L G.q).filter fun z =>
    G.kind s z = .full ∧ G.closeToEdge s .full (r-9) z ∧
      z ∉ Heat.hotZone d L G.q G.M R C₂ (G.phase s .full) F r

lemma earning_near (hM : r+10 ≤ G.M) (F : Heat.Family (Fin n) d L) :
    (G.earning s r R C₂ F).biUnion (neighborhood d G.q 3) ⊆ G.collar s (G.M-1) := by
  intro a ha
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp ha
  obtain ⟨hc,hn,hh,_⟩ := Finset.mem_filter.mp hz
  have hc' : z ∈ G.centers 0 := by rwa [G.centers_zero]
  have hac := neighborhood_subset_corners G.grid.divides hc ha
  exact G.collar_step (by rwa [G.centers_zero])
    (Finset.mem_filter.mp (G.in_band hc' hn hh)).1
    ((mem_neighborhood_iff G.grid.positive G.grid.divides hc hac).mp ha) (by omega)

lemma profile_kept {π : Law (Region d L)} (hr : 10 ≤ r)
    (hloc : ∀ I, 0 < π.weight I → G.NearDense s r I) {z x : V d L}
    (hd : G.closeToEdge s .full (r-9) z)
    (hx : torusMaxDist (Whitney.cornerOf G.q x) z ≤ 2*G.q) :
    extProfile π x = 1 := by
  have hzx : torusMaxDist z (Whitney.cornerOf G.q x) ≤ 2*G.q := by
    rwa [Whitney.torusMaxDist_comm]
  have he := withinDist_step hzx hd
  have hxt (I) (hi : 0 < π.weight I) : x ∉ I := by
    intro h
    obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp ((hloc I hi).1 h)
    have hxy' : torusMaxDist x y ≤ 2*G.q := by exact_mod_cast hxy
    have hnear := Exterior.corners_near G.grid (x := x) (y := y) (k := 2) hxy'
    exact (mem_outerRegion_iff G.grid.positive G.grid.divides (G.phase s .full) r y).mp hy
      (withinDist_mono (by omega : r-9+2+2 ≤ r) (withinDist_step hnear he))
  have h1 : 1 ≤ extProfile π x ^ 2 := by
    rw [Outside.extProfile_sq]
    refine (π.mean_const 1).symm.le.trans (π.mean_le fun I hi => ?_)
    simp [hxt I hi]
  nlinarith only [h1,Outside.extProfile_le_one π x,Outside.extProfile_nonneg π x]


lemma earning_kept {π : Law (Region d L)} (hr : 10 ≤ r)
    (hloc : ∀ I, 0 < π.weight I → G.NearDense s r I)
    (F : Heat.Family (Fin n) d L) {z x : V d L}
    (hz : z ∈ G.earning s r R C₂ F) (hx : torusMaxDist (Whitney.cornerOf G.q x) z ≤ 2*G.q) :
    extProfile π x * psiHot G.q
      (Heat.hotCore d L G.q G.M R C₂ (G.phase s .full) F r) x = 1 := by
  obtain ⟨hc,_,hd,hn⟩ := Finset.mem_filter.mp hz
  have hxc := Whitney.cornerOf_mem_corners (q := G.q) x
  have hne := (mem_neighborhood_iff G.grid.positive G.grid.divides (r := 2) hc hxc).mpr hx
  have hf : x ∈ Absorb.fiveCube d L G.q z := by
    unfold Absorb.fiveCube Absorb.nearCube
    exact Finset.mem_biUnion.mpr ⟨Whitney.cornerOf G.q x,hne,Whitney.mem_cube_cornerOf G.grid.positive x⟩
  rw [G.profile_kept hr hloc hd hx,one_mul]
  exact (Heat.psiHot_eq_one_on_fiveCube_of_not_mem_hotZone (M := G.M) (r := r)
    (R := R) (C₂ := C₂) (u := G.phase s .full) (f := F) (a := z) (x := x)
    G.grid.positive G.grid.divides hc hn hf).1

lemma dual_cover {I : Region d L} (hi : G.NearDense s r I) (hr : 10 ≤ r)
    (hM : r+10 ≤ G.M) (t : Draw d G.q) :
    (I ∪ G.lowSide s t)ᶜ ⊆ (G.collar s (G.M-1)).biUnion (enlarged d L G.q) := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨_,G.collar_mono s (by omega : r+2 ≤ G.M-1)
    (G.complement_collar hi hr t hx),Outside.cube_subset_enlarged
    (cornerOf_mem_corners _ _) (mem_cube_cornerOf G.grid.divides x)⟩

end ExactHubbard.Layout
