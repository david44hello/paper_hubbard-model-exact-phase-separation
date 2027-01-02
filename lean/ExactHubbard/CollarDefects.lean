-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WeightedSites
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Leaf
variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
  {T A : SetOfSites d L} {ψ : Vec d L} {U b c₅ : ℝ} {r t : ℕ}

abbrev foot (x : V d L) := cornerOf d L G.q x

lemma foot_center (x : V d L) : G.foot x ∈ G.centers 0 := by
  rw [G.centers_zero]
  exact cornerOf_mem_corners _ _

lemma mem_sites_iff (ht : T ⊆ G.centers 0) (x : V d L) :
    x ∈ T.biUnion (cube G.q) ↔ G.foot x ∈ T := by
  rw [G.centers_zero] at ht
  constructor
  · intro h
    obtain ⟨a,ha,hh⟩ := Finset.mem_biUnion.mp h
    rwa [foot,(cornerOf_eq_iff G.grid.divides _ (ht ha)).mpr hh]
  · exact fun h => Finset.mem_biUnion.mpr ⟨_,h,mem_cube_cornerOf G.grid.divides x⟩

lemma chi_step {x a : V d L} (ha : a ∈ G.centers 0) (hχ : G.grid.χ a x ≠ 0) :
    torusMaxDist a (G.foot x) ≤ G.q := by
  rw [G.centers_zero] at ha
  obtain ⟨y,hy,hd⟩ := G.grid.support a ha x hχ
  rw [torusMaxDist_comm]
  have hh := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1)
    G.grid.positive G.grid.divides (cornerOf_mem_corners _ x) ha
    (mem_cube_cornerOf G.grid.divides x) hy (by omega)
  simpa using hh

lemma collar_step {x a : V d L} (ha : a ∈ G.centers 0) (hx : x ∈ G.collar s r)
    (hd : torusMaxDist a x ≤ t * G.q) {k : ℕ} (hk : r + t ≤ k) :
    a ∈ G.collar s k := by
  obtain ⟨_,y,hy,hxy⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨ha,y,hy,(Whitney.torusMaxDist_triangle a x y).trans ?_⟩
  rw [Nat.add_comm] at hk
  exact (Nat.add_le_add hd hxy).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hk)

lemma collar_mono (s : G.Record) (hr : r ≤ t) : G.collar s r ⊆ G.collar s t := by
  intro a ha
  obtain ⟨hc,y,hy,h⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hc,y,hy,h.trans (Nat.mul_le_mul_right _ hr)⟩

lemma near_support (ht : T ⊆ G.collar s r) (hr : r+1 ≤ G.M)
    {x : V d L} (hx : G.fraction T x ≠ 0) : x ∈ G.nearSites s := by
  obtain ⟨a,ha,hd⟩ := G.fraction_support (ht.trans (Finset.filter_subset _ _)) hx
  apply (G.mem_sites_iff (Finset.filter_subset _ _) x).mpr
  exact G.collar_step (G.foot_center x) (ht ha) (by simpa using hd : torusMaxDist (G.foot x) a ≤ 1*G.q) hr

lemma charge_eq (hu : 0 < U) (X : Occupation d L) {a : V d L} (ha : a ∈ G.centers 0) :
    G.cubeCharge X a = rhoStarConst d * G.scale U 0 ^ d.toNat * G.u U X 0 a := by
  have hr := Sec1.rhoStarConst_pos d
  have hs := G.positive_scale hu 0
  simp only [u,χsq,G.base_eq ha,Finset.sum_singleton,cubeCharge]
  field_simp

def countFactor (d : Dim) (M : ℕ) (z : ℝ) :=
  rhoStarConst d * z ^ d.toNat * (4 * collarFactor d M + 1)

lemma collar_charge (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ)
    (ht : T ⊆ G.collar s G.M) (hM : 1 ≤ G.M) :
    (∑ X, ‖ψ X‖^2 * ∑ a ∈ T, G.cubeCharge X a) ≤
      countFactor d G.M (G.scale U 0) * G.payment U s ψ := by
  have hρ := Sec1.rhoStarConst_pos d
  have hz := G.positive_scale hu 0
  rw [payment,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases hzero : ψ X = 0
  · simp [hzero]
  have hf := G.leaf_fits hb.1 hs (show G.amplitude U b c₅ s X ≠ 0 from fun h => hzero (ho X h))
  have hw : (∑ a ∈ T, G.u U X 0 a) ≤
      (4 * collarFactor d G.M + 1) * G.pay U s X (G.centers 0) := by
    refine le_trans ?_ (G.count_in_collar hs hf hb hM)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity))
    exact Finset.sum_le_sum fun _ _ => (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  rw [Finset.sum_congr rfl (fun a ha => G.charge_eq hu X (Finset.mem_filter.mp (ht ha)).1),
    ← Finset.mul_sum,countFactor]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity :
    0 ≤ rhoStarConst d * G.scale U 0 ^ d.toNat)) (sq_nonneg ‖ψ X‖)).trans_eq (by ring)

theorem defects_in_collar (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (hr : r + 2 ≤ G.M) (ha : ∀ x ∈ A, G.foot x ∈ G.collar s r) :
    let f := Pure (d := d) ψ hn
    ∑ x ∈ A, count f x ≤ countFactor d G.M (G.scale U 0) * G.payment U s ψ +
      2 * f.avg (localDoublons (G.nearSites s)) := by
  intro f
  have ht : G.collar s (r+1) ⊆ G.centers 0 := Finset.filter_subset _ _
  have he (x) (hx : x ∈ A) : G.fraction (G.collar s (r+1)) x = 1 := by
    refine G.fraction_one ht fun a hz hχ => G.collar_step (t := 1) hz (ha x hx) ?_ le_rfl
    simpa using G.chi_step hz hχ
  exact (G.count_of_fraction hn ht he (fun _ => G.near_support (Finset.Subset.refl _)
    (by omega))).trans (add_le_add_left (G.collar_charge hu hb hs ho
      (G.collar_mono s (by omega : r+1 ≤ G.M)) (by omega)) _)

end ExactHubbard.Layout
