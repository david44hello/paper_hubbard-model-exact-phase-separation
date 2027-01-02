-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Tree
public import FixedU.BlockTree
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.Blocks
open scoped Classical
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Outside occupation counts and the inside electron count, with no
truncation of negative missing charge. -/
def numbers (S : SetOfSites d L) (X : Occupation d L) : (V d L → ℕ) × ℕ :=
  (fun x => if x ∈ S then 0 else occupancy (d := d) X x,
    (X.filter fun p => p.1 ∈ S).card)

def numberKey (S : SetOfSites d L) (X : Occupation d L) :
    ↥(Finset.univ.image (numbers (d := d) S)) :=
  ⟨numbers (d := d) S X, Finset.mem_image_of_mem _ (Finset.mem_univ X)⟩

lemma same_counts {S : SetOfSites d L} {X Y : Occupation d L}
    (h : numberKey (d := d) S Y = numberKey (d := d) S X) :
    compatible (d := d) X Y S := by
  have he : numbers (d := d) S X = numbers (d := d) S Y := congrArg Subtype.val h.symm
  constructor
  · intro x hx
    simpa [numbers,hx] using congrFun (congrArg Prod.fst he) x
  · have h' : (X.filter fun p => p.1 ∈ S).card = (Y.filter fun p => p.1 ∈ S).card :=
      congrArg Prod.snd he
    rw [missing, missing, h']

lemma eigenvalue {A N : Op d L} {f : Occupation d L → ℕ}
    (hn : ∀ ψ X, N ψ X = (f X:ℂ) * ψ X) (ha : Commute A N)
    {X Y : Occupation d L} {z : ℂ}
    (h : A (EuclideanSpace.single Y z) X ≠ 0) : f X = f Y := by
  have hy : N (EuclideanSpace.single Y z) = (f Y:ℂ) • EuclideanSpace.single Y z := by
    ext T
    rw [hn, PiLp.smul_apply, smul_eq_mul]
    by_cases ht : T = Y
    · subst T; rfl
    · simp [ht]
  have hc : N (A (EuclideanSpace.single Y z)) =
      (f Y:ℂ) • A (EuclideanSpace.single Y z) := by
    rw [← Module.End.mul_apply, ← ha.eq, Module.End.mul_apply,hy,map_smul]
  have he := congrArg (fun ψ : Vec d L => ψ X) hc
  change N _ X = ((f Y:ℂ) • A (EuclideanSpace.single Y z)) X at he
  rw [hn, PiLp.smul_apply, smul_eq_mul] at he
  exact_mod_cast (mul_right_cancel₀ h he : (f X:ℂ) = (f Y:ℂ))

lemma outside_count (x : V d L) (ψ : Vec d L) (X : Occupation d L) :
    siteNumber x ψ X = (occupancy (d := d) X x:ℂ) * ψ X := by
  rw [siteNumber_apply, siteOcc, occupancy, Finset.sum_boole]

lemma number_entry {S : SetOfSites d L} {A : Op d L}
    (ho : OutsideCommute S A) (hn : Commute A (localElectrons S))
    {X Y : Occupation d L} {z : ℂ}
    (h : A (EuclideanSpace.single Y z) X ≠ 0) :
    numberKey (d := d) S X = numberKey (d := d) S Y := by
  apply Subtype.ext
  change numbers (d := d) S X = numbers (d := d) S Y
  apply Prod.ext
  · funext x
    by_cases hx : x ∈ S
    · simp [numbers,hx]
    · simpa [numbers,hx] using eigenvalue (d := d) (outside_count (d := d) x) (ho.siteNumber hx) h
  · exact eigenvalue (d := d) (localElectrons_apply S) hn h

lemma sum_entries (A : Op d L) (ψ : Vec d L) (X : Occupation d L) :
    A ψ X = ∑ Y, A (EuclideanSpace.single Y (ψ Y)) X := by
  have ht : (∑ Y, EuclideanSpace.single Y (ψ Y)) = ψ := by
    ext T
    simp
  have hh := congrArg (fun χ : Vec d L => A χ X) ht.symm
  simpa using hh

def localMap (A : Op d L) : Vec d L →L[ℂ] Vec d L :=
  LinearMap.toContinuousLinearMap A

theorem respects_numbers {S : SetOfSites d L} {A : Op d L}
    (ho : OutsideCommute S A) (hn : Commute A (localElectrons S)) :
    Respects (localMap (d := d) A) (numberKey (d := d) S) := by
  have hz₀ (Y : Occupation d L) : (EuclideanSpace.single Y (0:ℂ) : Vec d L) = 0 := by
    ext T; simp
  intro k ψ
  ext X
  change A (part (numberKey (d := d) S) k ψ) X = part (numberKey (d := d) S) k (A ψ) X
  rw [part_apply, sum_entries (d := d) A, sum_entries (d := d) A ψ]
  split
  · rename_i hx
    apply Finset.sum_congr rfl
    intro Y _
    rw [part_apply]
    by_cases hy : numberKey (d := d) S Y = k
    · rw [ite_eq_left hy]
    rw [ite_eq_right hy]
    have hz : A (EuclideanSpace.single Y (ψ Y)) X = 0 := by
      by_contra hh
      exact hy ((number_entry ho hn hh).symm.trans hx)
    simp [hz,hz₀]
  · rename_i hx
    apply Finset.sum_eq_zero
    intro Y _
    rw [part_apply]
    split
    · rename_i hy
      by_contra hh
      exact hx ((number_entry ho hn hh).trans hy)
    · simp [hz₀]

lemma osc_compare (S : SetOfSites d L) (β : Occupation d L → ℝ) (X : Occupation d L) :
    osc (numberKey (d := d) S) β (numberKey (d := d) S X) ≤ Osc (d := d) β X S := by
  have bound (Y W : Occupation d L) (hy : numberKey (d := d) S Y = numberKey (d := d) S X)
      (hw : numberKey (d := d) S W = numberKey (d := d) S X) :
      |β Y - β W| ≤ Osc (d := d) β X S := by
    refine le_csSup ?_ ⟨Y,W,same_counts hy,same_counts hw,rfl⟩
    refine (Set.finite_range (fun z : Occupation d L × Occupation d L =>
      |β z.1 - β z.2|)).bddAbove.mono ?_
    rintro _ ⟨a,b,_,_,rfl⟩
    exact ⟨(a,b),rfl⟩
  exact osc_le ((abs_nonneg _).trans (bound X X rfl rfl)) bound

theorem local_split (S : SetOfSites d L) (A : Op d L) (ho : OutsideCommute S A)
    (hn : Commute A (localElectrons S)) (ψ : Vec d L) (β : Occupation d L → ℝ) :
    expect A (weighted (d := d) (Real.cos ∘ β) ψ) +
    expect A (weighted (d := d) (Real.sin ∘ β) ψ) ≤
    expect A ψ + 2 * onorm (d := d) A * ∑ X, ‖ψ X‖^2 * Osc (d := d) β X S ^ 2 := by
  apply (node (respects_numbers ho hn) ψ β).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hlo := le_osc (β := β) (key := numberKey (d := d) S) (i := X) rfl rfl
  exact pow_le_pow_left₀ ((abs_nonneg _).trans hlo) (osc_compare S β X) 2

end ExactHubbard
