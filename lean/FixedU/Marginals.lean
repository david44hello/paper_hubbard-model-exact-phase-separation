-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ExchangeTerms
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace
namespace Spin
open Swap
variable {d : Dim} {L : ℕ} [NeZero L]
variable {P : Occupation d L} {g : Occupation d L → ℝ} {s : SignRule (V d L × Fin 2)}
variable {ψ φ : Vec d L}

lemma expect_add (A B : Op d L) (x : Vec d L) :
    expect (A+B) x = expect A x + expect B x := by simp [expect,inner_add_right]

lemma sum_local (hs : LocalSigns P s) (hg : Gauge s g)
    (hp : ψ ∈ projectedSpace (V d L)) (hφ : ‖φ‖ = 1)
    (hF : ∀ Y, splice P g ψ φ Y ∈ projectedSpace (V d L))
    {S : SetOfSites d L} (hS : ∀ x ∈ S, ∀ i, (x,i) ∈ P) (p : Recipe d) :
    (∑ Y, expect (compress (d := d) (localTerm p S)) (splice P g ψ φ Y)) =
      expect (compress (d := d) (localTerm p S)) ψ := by
  rw [proj_expect _ hp]
  have he := (local_natural (d := d) hs hg S hS p).eval hg ψ φ hφ
  exact (Finset.sum_congr rfl (fun Y _ => proj_expect (d := d) _ (hF Y))).trans he

lemma sum_bond (hs : LocalSigns P s) (hg : Gauge s g) (hφ : ‖φ‖ = 1)
    (J : ℝ) (x y : V d L) (hx : ∀ i, (x,i) ∈ P) (hy : ∀ i, (y,i) ∈ P) :
    ∑ Y, bond J (splice P g ψ φ Y) x y = bond J ψ x y := by
  unfold bond
  by_cases ha : (torusGraph d.toNat L).Adj x y
  · simp only [ha,ite_true,← Finset.mul_sum,(singlet_natural (d := d) hs hg x y hx hy).eval hg ψ φ hφ]
  · simp [ha]

theorem sum_inside (hs : LocalSigns P s) (hg : Gauge s g)
    (hp : ψ ∈ projectedSpace (V d L)) (hφ : ‖φ‖ = 1)
    (hF : ∀ Y, splice P g ψ φ Y ∈ projectedSpace (V d L))
    {S : SetOfSites d L} (hS : ∀ x ∈ S, ∀ i, (x,i) ∈ P) (Z : Perturbation d) (J : ℝ) :
    ∑ Y, terms Z J (splice P g ψ φ Y) S = terms Z J ψ S := by
  unfold terms
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [Perturbation.term,expect_add (d := d),Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (sum_local hs hg hp hφ hF hS Z.short)
      (sum_local hs hg hp hφ hF hS Z.tail)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases he : ({x,y} : SetOfSites d L) = S
  · simp only [he,ite_true]
    exact sum_bond hs hg hφ J x y (hS x (by rw [←he]; simp)) (hS y (by rw [←he]; simp))
  · simp [he]

/-- A finite mixture at half filling preserving the two designated
marginals for every local exchange or perturbation term off the cut. -/
theorem replace_region (Z : Perturbation d) (J : ℝ) (A : SetOfSites d L)
    (hp : ψ ∈ projectedSpace (V d L)) (hA : Perturbation.noVacancy (d := d) A ψ)
    (hψ : ‖ψ‖ = 1) (hf : φ ∈ sectorP d L 0) (hφ : ‖φ‖ = 1) :
    ∃ F : Occupation d L → Vec d L, (∀ i, F i ∈ sectorP d L 0) ∧
      ∑ i, ‖F i‖^2 = 1 ∧
      (∀ S ⊆ A, ∑ i, terms Z J (F i) S = terms Z J ψ S) ∧
      (∀ S, Disjoint S A → ∑ i, terms Z J (F i) S = terms Z J φ S) := by
  let P := sites (d := d) A
  obtain ⟨g,hg⟩ := gauge_exists (separate P)
  have hF := splice_mem (d := d) A g hp hA hf
  refine ⟨splice P g ψ φ, hF, mass P hg hψ hφ, ?_, ?_⟩
  · intro S hs
    exact sum_inside (inside P) hg hp hφ (fun i => (hF i).1)
      (fun x hx i => (sites_mem (d := d) A x i).mpr (hs hx)) Z J
  · intro S hs
    have hF' (Y : Occupation d L) : splice Pᶜ g φ ψ Y ∈ projectedSpace (V d L) := by
      rw [Swap.flip]; exact (hF Y).1
    have hS : ∀ x ∈ S, ∀ i, (x,i) ∈ Pᶜ := fun x hx i => Finset.mem_compl.mpr
      (fun h => Finset.disjoint_left.mp hs hx ((sites_mem (d := d) A x i).mp h))
    simpa only [Swap.flip] using sum_inside (outside P) hg hf.1 hψ hF' hS Z J
end Spin

end FixedU
