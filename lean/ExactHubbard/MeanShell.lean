-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Spatial
public import ExactHubbard.CountCharge
public import FixedU.RemovalOps
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L]

private lemma shell_single (x : V d L) (X : Occupation d L) :
    missing (d := d) {x} X =
      (if (x, (0 : Fin 2)) ∉ X ∧ (x, (1 : Fin 2)) ∉ X then (1 : ℝ) else 0) -
      (if (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X then (1 : ℝ) else 0) := by
  rw [missing_formula]
  by_cases h0 : (x, (0 : Fin 2)) ∈ X <;>
    by_cases h1 : (x, (1 : Fin 2)) ∈ X <;>
    simp [FixedU.doublons, h0, h1]
  have hf : ({x} : Finset (V d L)).filter
      (fun y => (y, (0 : Fin 2)) ∉ X ∧ (y, (1 : Fin 2)) ∉ X) = {x} := by
    apply Finset.filter_eq_self.mpr
    intro y hy
    have hyx : y = x := Finset.mem_singleton.mp hy
    subst y
    exact ⟨h0, h1⟩
  rw [hf]
  simp

private lemma shell_abs_single (x : V d L) (X : Occupation d L) :
    |missing (d := d) {x} X| =
      (if x ∈ vacant (d := d) X then (1 : ℝ) else 0) +
      (if x ∈ doublons (d := d) X then (1 : ℝ) else 0) := by
  rw [shell_single]
  by_cases h0 : (x, (0 : Fin 2)) ∈ X <;>
    by_cases h1 : (x, (1 : Fin 2)) ∈ X <;>
    simp [vacant, FixedU.doublons, h0, h1]

private lemma shell_sum_abs (X : Occupation d L) :
    (∑ x : V d L, |missing (d := d) {x} X|) =
      ((vacant (d := d) X).card : ℝ) + (doublons (d := d) X).card := by
  have hb (B : SetOfSites d L) :
      (∑ x : V d L, if x ∈ B then (1 : ℝ) else 0) = (B.card : ℝ) := by
    have hf : Finset.univ.filter (fun x : V d L => x ∈ B) = B := by
      ext x
      simp
    rw [Finset.sum_boole, hf]
  simp_rw [shell_abs_single]
  rw [Finset.sum_add_distrib, hb, hb]

private lemma shell_missing_sum (B : SetOfSites d L) (X : Occupation d L) :
    missing (d := d) B X = ∑ x ∈ B, missing (d := d) {x} X := by
  have hi : B ∩ doublons (d := d) X =
      B.filter (fun x => (x, (0 : Fin 2)) ∈ X ∧ (x, (1 : Fin 2)) ∈ X) := by
    ext x
    simp [FixedU.doublons]
  rw [missing_formula, hi]
  simp_rw [shell_single]
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]

private lemma shell_missing_indicator (B : SetOfSites d L) (X : Occupation d L) :
    missing (d := d) B X =
      ∑ x : V d L, (if x ∈ B then (1 : ℝ) else 0) * missing (d := d) {x} X := by
  rw [shell_missing_sum]
  calc
    (∑ x ∈ B, missing (d := d) {x} X) =
        ∑ x ∈ B, (if x ∈ B then (1 : ℝ) else 0) * missing (d := d) {x} X := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [hx]
    _ = ∑ x : V d L,
        (if x ∈ B then (1 : ℝ) else 0) * missing (d := d) {x} X := by
      apply Finset.sum_subset (Finset.subset_univ B)
      intro x hx hxB
      simp [hxB]

private lemma shell_discrepancy (Q : ℕ) (u : ℝ) (χ : V d L → ℝ)
    (z : V d L) (X : Occupation d L) :
    |centered (d := d) Q z u X - smooth (d := d) χ u X| ≤
      ∑ x : V d L, |(if x ∈ cube Q z then (1 : ℝ) else 0) - χ x| *
        |missing (d := d) {x} X| := by
  have heq :
      centered (d := d) Q z u X - smooth (d := d) χ u X =
        ∑ x : V d L, ((if x ∈ cube Q z then (1 : ℝ) else 0) - χ x) *
          missing (d := d) {x} X := by
    change
      (missing (d := d) (cube Q z) X - u) -
          ((∑ x : V d L, χ x * missing (d := d) {x} X) - u) = _
    calc
      (missing (d := d) (cube Q z) X - u) -
          ((∑ x : V d L, χ x * missing (d := d) {x} X) - u) =
          missing (d := d) (cube Q z) X -
            ∑ x : V d L, χ x * missing (d := d) {x} X := by
        ring
      _ = ∑ x : V d L,
          ((if x ∈ cube Q z then (1 : ℝ) else 0) - χ x) *
            missing (d := d) {x} X := by
        rw [shell_missing_indicator, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        ring
  rw [heq]
  calc
    |∑ x : V d L, ((if x ∈ cube Q z then (1 : ℝ) else 0) - χ x) *
        missing (d := d) {x} X| ≤
        ∑ x : V d L, |((if x ∈ cube Q z then (1 : ℝ) else 0) - χ x) *
          missing (d := d) {x} X| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : V d L, |(if x ∈ cube Q z then (1 : ℝ) else 0) - χ x| *
        |missing (d := d) {x} X| := by
      simp_rw [abs_mul]

private lemma shell_config_bound (Q : ℕ) (u : ℝ)
    (χ : V d L → V d L → ℝ) {A : ℝ}
    (hs : ∀ x, (∑ z, |(if x ∈ cube Q z then (1 : ℝ) else 0) - χ z x|) ≤ A)
    (X : Occupation d L) :
    (∑ z : V d L,
      |centered (d := d) Q z u X - smooth (d := d) (χ z) u X|) ≤
      A * (((vacant (d := d) X).card : ℝ) + (doublons (d := d) X).card) := by
  calc
    (∑ z : V d L,
        |centered (d := d) Q z u X - smooth (d := d) (χ z) u X|) ≤
        ∑ z : V d L, ∑ x : V d L,
          |(if x ∈ cube Q z then (1 : ℝ) else 0) - χ z x| *
            |missing (d := d) {x} X| := by
      apply Finset.sum_le_sum
      intro z hz
      exact shell_discrepancy Q u (χ z) z X
    _ = ∑ x : V d L,
        (∑ z : V d L, |(if x ∈ cube Q z then (1 : ℝ) else 0) - χ z x|) *
          |missing (d := d) {x} X| := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ x : V d L, A * |missing (d := d) {x} X| := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)
    _ = A * ∑ x : V d L, |missing (d := d) {x} X| := by
      rw [Finset.mul_sum]
    _ = A * (((vacant (d := d) X).card : ℝ) + (doublons (d := d) X).card) := by
      rw [shell_sum_abs]

private lemma shell_sector_support {h : ℕ} {ψ : Vec d L}
    (hψ : ψ ∈ sectorH d L h) (X : Occupation d L) (hX : ψ X ≠ 0) :
    X.card = torusSites d L - h := by
  by_contra hc
  exact hX (hψ X hc)

theorem mean_shell {h Q : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hψ : ψ ∈ sectorH d L h) (hn : ‖ψ‖ = 1) (u : ℝ)
    (χ : V d L → V d L → ℝ) {A : ℝ} (_ha : 0 ≤ A)
    (hs : ∀ x, (∑ z, |(if x ∈ cube Q z then (1:ℝ) else 0) - χ z x|) ≤ A) :
    (∑ z : V d L, countMean ψ (centered (d := d) Q z u)
      (smooth (d := d) (χ z) u)) ≤ A * ((h:ℝ) + 2 * expect (D d L) ψ) := by
  have hmass : (∑ X : Occupation d L, ‖ψ X‖ ^ 2) = 1 := by
    simpa only [hn, one_pow] using (EuclideanSpace.norm_sq_eq ψ).symm
  have hbalance (X : Occupation d L) (hX : ψ X ≠ 0) :
      ((vacant (d := d) X).card : ℝ) + (doublons (d := d) X).card =
        (h : ℝ) + 2 * (doublons (d := d) X).card := by
    have hc := shell_sector_support hψ X hX
    have hb := card_add_vacant_eq (d := d) X
    have he :
        (vacant (d := d) X).card + (doublons (d := d) X).card =
          h + 2 * (doublons (d := d) X).card := by
      omega
    exact_mod_cast he
  calc
    (∑ z : V d L, countMean ψ (centered (d := d) Q z u)
        (smooth (d := d) (χ z) u)) =
        ∑ X : Occupation d L, ‖ψ X‖ ^ 2 *
          ∑ z : V d L,
            |centered (d := d) Q z u X - smooth (d := d) (χ z) u X| := by
      unfold countMean
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro X hX
      rw [Finset.mul_sum]
    _ ≤ ∑ X : Occupation d L, ‖ψ X‖ ^ 2 *
        (A * ((h : ℝ) + 2 * (doublons (d := d) X).card)) := by
      apply Finset.sum_le_sum
      intro X hX
      by_cases hz : ψ X = 0
      · simp [hz]
      · have hc := shell_config_bound Q u χ hs X
        rw [hbalance X hz] at hc
        exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (∑ X : Occupation d L, A * ((h : ℝ) * ‖ψ X‖ ^ 2)) +
        ∑ X : Occupation d L,
          (A * 2) * (‖ψ X‖ ^ 2 * (doublons (d := d) X).card) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro X hX
      ring
    _ = A * ((h : ℝ) * (∑ X : Occupation d L, ‖ψ X‖ ^ 2) +
        2 * (∑ X : Occupation d L,
          ‖ψ X‖ ^ 2 * (doublons (d := d) X).card)) := by
      simp only [← Finset.mul_sum]
      ring
    _ = A * ((h : ℝ) + 2 * expect (D d L) ψ) := by
      rw [hmass, ← double_mean ψ]
      ring

end ExactHubbard.Space
