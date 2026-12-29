-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MixedCriterion
public import ExactHubbard.ContourReduction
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
variable {L : ℕ} [NeZero L] (G : Layout d L)
  {T A N : SetOfSites d L} {ψ : Vec d L}

def fraction (T : SetOfSites d L) (x : V d L) : ℝ :=
  ∑ a ∈ T, G.grid.χ a x ^ 2

lemma fraction_mem (ht : T ⊆ G.centers 0) (x : V d L) :
    G.fraction T x ∈ Set.Icc (0:ℝ) 1 := by
  rw [G.centers_zero] at ht
  exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _,
    (Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _).trans_eq
      (G.grid.partition x)⟩

lemma fraction_one (ht : T ⊆ G.centers 0) {x : V d L}
    (h : ∀ a ∈ G.centers 0, G.grid.χ a x ≠ 0 → a ∈ T) :
    G.fraction T x = 1 := by
  rw [G.centers_zero] at ht h
  exact (Finset.sum_subset ht (fun a ha hn =>
    by rw [not_ne_iff.mp (mt (h a ha) hn)]; norm_num)).trans
    (G.grid.partition x)

lemma fraction_support (ht : T ⊆ G.centers 0) {x : V d L}
    (h : G.fraction T x ≠ 0) :
    ∃ a ∈ T, torusMaxDist (cornerOf d L G.q x) a ≤ G.q := by
  obtain ⟨a,ha,hχ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [G.centers_zero] at ht
  obtain ⟨y,hy,hd⟩ := G.grid.support a (ht ha) x (fun he => hχ (by simp [he]))
  have hh := Absorb.torusMaxDist_corners_le_of_mem_cube (m := 1)
    G.grid.positive G.grid.divides (cornerOf_mem_corners _ x) (ht ha)
    (mem_cube_cornerOf G.grid.divides x) hy (by omega)
  exact ⟨a,ha,by simpa using hh⟩

lemma avg_site_charge (hn : ‖ψ‖ = 1) (x : V d L) :
    (Pure (d := d) ψ hn).avg (emptyOp x) - (Pure (d := d) ψ hn).avg (doubleOp x) =
      ∑ X, ‖ψ X‖^2 * missing (d := d) {x} X := by
  rw [← avg_sub]
  have he : emptyOp x - doubleOp x = chargeOp (d := d) {x} := by
    simp [chargeOp,localVacancies,localDoublons]
  rw [he]
  change (∑ _ : Fin 1, expect (chargeOp (d := d) {x}) ψ) = _
  rw [Fin.sum_univ_one,expect,PiLp.inner_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [chargeOp_singleton_apply (d := d),← smul_eq_mul,inner_smul_right,
    inner_self_eq_norm_sq_to_K,Complex.re_ofReal_mul]
  simp [← Complex.ofReal_pow,mul_comm]

lemma mean_fraction (hn : ‖ψ‖ = 1) (T : SetOfSites d L) :
    let f := Pure (d := d) ψ hn
    ∑ x, G.fraction T x * (f.avg (emptyOp x) - f.avg (doubleOp x)) =
      ∑ X, ‖ψ X‖^2 * ∑ a ∈ T, G.cubeCharge X a := by
  dsimp only
  simp_rw [avg_site_charge (d := d) hn,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro X _
  simp only [fraction,cubeCharge,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Sum the partition first. A site in the buffer contributes at most
one weighted doublon even when it lies in several enlarged cubes. -/
theorem count_of_fraction (hn : ‖ψ‖ = 1) (ht : T ⊆ G.centers 0)
    (ha : ∀ x ∈ A, G.fraction T x = 1) (hs : ∀ x, G.fraction T x ≠ 0 → x ∈ N) :
    let f := Pure (d := d) ψ hn
    ∑ x ∈ A, count f x ≤
      (∑ X, ‖ψ X‖^2 * ∑ a ∈ T, G.cubeCharge X a) + 2 * f.avg (localDoublons N) := by
  intro f
  have hc : (∑ x ∈ A, count f x) ≤ ∑ x, G.fraction T x * count f x := by
    calc
      _ = ∑ x ∈ A, G.fraction T x * count f x :=
        Finset.sum_congr rfl fun x hx => by rw [ha x hx,one_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
        mul_nonneg (G.fraction_mem ht x).1 (count_nonneg f x)
  have hd : (∑ x, G.fraction T x * f.avg (doubleOp x)) ≤ f.avg (localDoublons N) := by
    rw [localDoublons,avg_sum,← Finset.sum_subset (Finset.subset_univ N)
      (f := fun x => G.fraction T x * f.avg (doubleOp x))
      (fun x _ hx => by rw [not_ne_iff.mp (mt (hs x) hx),zero_mul])]
    exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (avg_double f x) (G.fraction_mem ht x).2
  rw [← G.mean_fraction hn]
  simp only [Join.count_eq,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hc ⊢
  dsimp only [f] at hc hd ⊢
  linarith only [hc,hd]

end ExactHubbard.Layout
