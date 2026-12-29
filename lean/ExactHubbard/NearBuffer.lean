-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CollarDefects
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf Restore
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {A N : SetOfSites d L} {U : ℝ} {r : ℕ}

lemma foot_near {x y : V d L} {k : ℕ} (h : torusMaxDist x y ≤ k * G.q) :
    torusMaxDist (G.foot x) (G.foot y) ≤ k * G.q :=
  Absorb.torusMaxDist_corners_le_of_mem_cube G.grid.positive G.grid.divides
    (cornerOf_mem_corners _ x) (cornerOf_mem_corners _ y)
    (mem_cube_cornerOf G.grid.divides x) (mem_cube_cornerOf G.grid.divides y) h

lemma expanded_collar (hq : 2 ≤ G.q) (ha : ∀ x ∈ A, G.foot x ∈ G.collar s r) :
    ∀ y ∈ expandTwo (d := d) A, G.foot y ∈ G.collar s (r+1) := by
  intro y hy
  obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hy
  refine G.collar_step (t := 1) (G.foot_center y) (ha x hx) (G.foot_near ?_) le_rfl
  rw [torusMaxDist_comm,one_mul]
  rw [twoStep,Finset.mem_insert,Finset.mem_union] at h
  rcases h with rfl|h|h
  · rw [Whitney.torusMaxDist_self]; omega
  · rw [Whitney.torusMaxDist_of_adj (by simpa using h : (torusGraph d.toNat L).Adj x y)]
    omega
  obtain ⟨z,hz,ha'⟩ := Finset.mem_biUnion.mp h
  have ht := Whitney.torusMaxDist_triangle x z y
  rw [Whitney.torusMaxDist_of_adj (by simpa using hz : (torusGraph d.toNat L).Adj x z),
    Whitney.torusMaxDist_of_adj (by simpa using ha' : (torusGraph d.toNat L).Adj z y)] at ht
  omega

lemma sites_near (hr : r ≤ G.M) (ha : ∀ x ∈ A, G.foot x ∈ G.collar s r) :
    A ⊆ G.nearSites s :=
  fun x hx => (G.mem_sites_iff (Finset.filter_subset _ _) x).mpr (G.collar_mono s hr (ha x hx))

lemma D_subset (f : Ensemble d L) (h : A ⊆ N) :
    f.avg (localDoublons A) ≤ f.avg (localDoublons N) := by
  rw [localDoublons,localDoublons,avg_sum,avg_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => avg_double f _

lemma D_pos (f : Ensemble d L) (A : SetOfSites d L) :
    0 ≤ f.avg (localDoublons A) := by
  rw [localDoublons,avg_sum]
  exact Finset.sum_nonneg fun _ _ => avg_double f _

omit [NeZero L] in
lemma region_subset (hu : 0 < U) (h : A ⊆ N) :
    regionVol (d := d) U A ≤ regionVol (d := d) U N :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h))
    (pow_pos (polaronR_pos d hu) _).le

lemma pure_D (U : ℝ) (A : SetOfSites d L) {ψ : Vec d L} (hn : ‖ψ‖ = 1) :
    nearDoublons (d := d) U A ψ =
      polaronR d U ^ 2 * U * (Pure (d := d) ψ hn).avg (localDoublons A) := by
  unfold nearDoublons
  congr 1
  change _ = ∑ _ : Fin 1, expect (localDoublons (d := d) A) ψ
  rw [Fin.sum_univ_one]

lemma payment_nn (U : ℝ) (s : G.Record) (ψ : Vec d L) : 0 ≤ G.payment U s ψ :=
  Finset.sum_nonneg fun X _ => mul_nonneg (sq_nonneg _) (G.pay_nonneg U s X _)

end ExactHubbard.Layout
