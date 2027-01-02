-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripGeometry
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L q r : ℕ} [NeZero L] {U B : ℝ} {P : Law (Draw d q)} {O : Region d L}

def surface (q : ℕ) (O : Region d L) := (surfaceCubes d q O).biUnion (cube q)

lemma surface_disjoint (hd : q ∣ L) (O : Region d L) :
    Set.PairwiseDisjoint (↑(surfaceCubes d q O) : Set (V d L)) (cube q) := by
  intro x hx y hy hne
  exact Whitney.disjoint_cube_of_ne_corners hd (Finset.mem_filter.mp hx).1
    (Finset.mem_filter.mp hy).1 hne

lemma surface_count (hd : q ∣ L) (O : Region d L) (f : Ensemble d L) :
    ∑ x ∈ surface (d := d) q O, count f x = f.defects q O := by
  rw [surface,Finset.sum_biUnion (surface_disjoint hd O),Ensemble.defects]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [avg_add,localVacancies,localDoublons,avg_sum,count_eq,Finset.sum_add_distrib]

lemma surface_size (hd : q ∣ L) (O : Region d L) :
    ((surface (d := d) q O).card:ℝ) = (surfaceCubes d q O).card * (q:ℝ)^d.toNat := by
  rw [surface,Finset.card_biUnion (surface_disjoint hd O)]
  simp_rw [cube_card q (Nat.le_of_dvd (NeZero.pos L) hd)]
  simp

def prob (d : Dim) (B : ℝ) (q r : ℕ) := 3*(d.toNat:ℝ)*B*((r:ℝ)+1)/q

theorem mean_zone (hq : 0 < q) (hd : q ∣ L) (hP : ProductLaw (d := d) P B)
    (ho : UnionGrid (d := d) q O) (hr : r ≤ q) (w : V d L → ℝ) (hw : ∀ x, 0 ≤ w x) :
    P.mean (fun t => ∑ x ∈ zone (d := d) (shift O t) r, w x) ≤
      prob d B q r * ∑ x ∈ surface (d := d) q O, w x := by
  let S := surface (d := d) q O
  let W (t : Draw d q) := zone (d := d) (shift O t) r
  have hs (t : Draw d q) : W t ⊆ S :=
    Low.strip_subset_surfaceCubes (d := d) hq (by exact_mod_cast hr : (r:ℝ) ≤ q) O t
  have eq (t : Draw d q) :
      ∑ x ∈ W t, w x = ∑ x ∈ S, w x * (if x ∈ W t then (1:ℝ) else 0) := by
    simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hs t)]
  change P.mean (fun t => ∑ x ∈ W t, w x) ≤ prob d B q r * ∑ x ∈ S, w x
  simp_rw [eq]
  rw [Law.mean_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Law.mean_scale,mul_comm (prob d B q r)]
  exact mul_le_mul_of_nonneg_left (Low.boundary_estimate hq hd P hP O ho r x) (hw x)

end ExactHubbard.Join
