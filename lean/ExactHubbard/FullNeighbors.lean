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

lemma full_neighbor (hr : 10 ≤ r)
    (ha : a ∈ corners d L G.q) (h₁ : G.closeToEdge s .full (r-3) a)
    (h₂ : ¬ G.closeToEdge s .full (r-8) a) {z : V d L}
    (hz : z ∈ neighborhood d G.q 1 a) :
    z ∈ G.collar s (r-2) ∧ G.kind s z = .full := by
  have hzc : z ∈ G.centers 0 := by
    rw [G.centers_zero]
    exact neighborhood_subset_corners G.grid.divides ha hz
  have hd : torusMaxDist z a ≤ 1 * G.q :=
    (mem_neighborhood_iff G.grid.positive G.grid.divides ha
      (by rwa [← G.centers_zero])).mp hz
  have hh : G.kind s z = .full := G.core_kind hzc
    (not_withinDist_step hd (fun h => h₂ (withinDist_mono (by omega : 0+1 ≤ r-8) h)))
  have hi : G.closeToEdge s .full (r-2) z := by
    rw [torusMaxDist_comm] at hd
    exact withinDist_mono (by omega : r-3+1 ≤ r-2) (withinDist_step hd h₁)
  exact ⟨(Finset.mem_filter.mp (G.in_band hzc hh hi)).1,hh⟩

lemma full_upper (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (ha : a ∈ G.collar s G.M) (hk : G.kind s a = .full) :
    ∑ X, ‖ψ X‖^2 * G.cubeCharge X a ≤ 3 * rhoStarConst d * G.scale U 0^d.toNat := by
  have hac := (Finset.mem_filter.mp ha).1
  have ht : G.tag s 0 a = .full := by
    have he := (G.read_collar hs ha).2.symm.trans hk
    unfold markKind at he
    split_ifs at he
    assumption
  have hρ := Sec1.rhoStarConst_pos d
  have hscale := G.positive_scale hu 0
  have hh (X : Occupation d L) :
      ‖ψ X‖^2 * G.cubeCharge X a ≤ ‖ψ X‖^2 * (3 * rhoStarConst d * G.scale U 0^d.toNat) := by
    by_cases hx : ψ X = 0
    · simp [hx]
    have hf := G.leaf_fits hb.1 hs (fun he => hx (ho X he)) 0 (Nat.zero_le _) a hac
    simp only [ht,margin,pow_zero] at hf
    have hl : G.u U X 0 a ≤ 3 := by linarith only [hf.2,hb.2]
    rw [G.charge_eq hu X hac]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ rhoStarConst d * G.scale U 0 ^ d.toNat)).trans_eq
        (by ring)) (sq_nonneg _)
  refine (Finset.sum_le_sum (s := Finset.univ) fun X _ => hh X).trans_eq ?_
  rw [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul]

lemma three_to_five (ha : a ∈ corners d L G.q) {x : V d L}
    (h : G.fraction (neighborhood d G.q 1 a) x ≠ 0) : x ∈ Absorb.fiveCube d L G.q a := by
  have ht : neighborhood d G.q 1 a ⊆ G.centers 0 := by
    rw [G.centers_zero]
    exact neighborhood_subset_corners G.grid.divides ha
  obtain ⟨z,hz,hx⟩ := G.fraction_support ht h
  have hd := (mem_neighborhood_iff G.grid.positive G.grid.divides ha
    (neighborhood_subset_corners G.grid.divides ha hz)).mp hz
  refine Finset.mem_biUnion.mpr ⟨G.foot x,?_,mem_cube_cornerOf G.grid.divides x⟩
  rw [mem_neighborhood_iff G.grid.positive G.grid.divides ha (cornerOf_mem_corners _ _)]
  refine (Whitney.torusMaxDist_triangle _ z _).trans ?_
  omega

end ExactHubbard.Layout
