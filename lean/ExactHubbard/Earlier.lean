-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Still
public import ExactHubbard.NearTriple
public import WeakExchange.WhitneyGrid
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s t : G.Record} {i : ℕ} {a x y : V d L} {U b : ℝ}
  {X : Occupation d L} {A : SetOfSites d L} {m : Mark}

lemma self_front (ha : a ∈ G.centers i) : a ∈ G.front i a :=
  Finset.mem_filter.mpr ⟨ha,by rw [Whitney.torusMaxDist_self]; omega⟩

lemma unchanged (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hz : G.pay U s X A = 0) (hsol : G.solid s A m) (ht : G.conforms t s)
    (hsub : G.baseSet i a ⊆ A) (hp : G.tag t i a ≠ .none) : G.tag t i a = m := by
  rw [← G.extend_tag ht hp]
  exact G.solid_read hs hx hu hb hi ha hz hsol hsub (by rwa [G.extend_tag ht hp])

lemma no_opening_two (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hz : G.pay U s X (G.triple i a) = 0)
    (hsol : G.solid s (G.triple i a) m) (ht : G.conforms t s) :
    ¬ G.rule2 t i a := by
  rintro ⟨⟨hi,hp,ha,hm,hn⟩,hd⟩
  have htag : ∀ y ∈ G.front i a, G.tag t i y ≠ .none → G.tag t i y = m := by
    intro y hy h
    exact G.unchanged hs hx hu hb hi (Finset.mem_filter.mp hy).1 hz hsol ht
      (Finset.subset_biUnion_of_mem _ hy) h
  have hf := htag a (G.self_front ha) hm
  exact hd ⟨hp,by rw [hf]; exact hsol.1,hn,fun y hy h => (htag y hy h).trans hf.symm⟩

lemma from_tip (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k)
    (hz : G.pay U s X (G.triple i a) = 0) (hsol : G.solid s (G.triple i a) m)
    (hr : G.reached t) (ht : G.conforms t s) (hquiet : ∀ j z, ¬ G.rule2 t j z)
    (hmax : ∀ j z, G.rule3 t j z → j ≤ i)
    (hy : y ∈ G.collar t G.M) (hT : y ∈ G.triple i a) :
    G.kind t y = markKind m := by
  obtain ⟨j,hj,z,hz',hy',hp,hn⟩ := G.find_tip hr (Finset.mem_filter.mp hy).1
  have hji : j ≤ i := by
    by_cases h : j = 0
    · omega
    have hact : G.active t j z := ⟨hj,by omega,hz',hp,hn⟩
    have hd : G.deep t j z := Classical.byContradiction fun h' => hquiet j z ⟨hact,h'⟩
    exact hmax j z ⟨hact,hd,Finset.not_disjoint_iff.mpr ⟨y,hy',hy⟩⟩
  have hk := G.unchanged hs hx hu hb hj hz' hz hsol ht (G.triple_sub hji hi hz' hy' hT) hp
  rw [G.inherited_kind hr hj hz' hy' hp hn,hk]

lemma level_room (hi : i ≤ G.k) (hp : 0 < i) (hm : G.k ≠ 0 → G.M+2 ≤ G.mult 1) :
    (G.M+1)*G.q ≤ G.sideAt i := by
  have hs := Nat.le_of_dvd (Nat.mul_pos (G.positive i) G.grid.positive)
    (G.level_dvd (show 1 ≤ i from hp))
  have he := hm (by omega)
  exact (Nat.mul_le_mul_right G.q (show G.M+1 ≤ G.mult 1 by omega)).trans hs

end ExactHubbard.Layout
