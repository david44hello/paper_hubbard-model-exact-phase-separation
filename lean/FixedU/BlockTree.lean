-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Window
public import WeakExchange.Tree
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open WeakExchange

open scoped InnerProductSpace

namespace Blocks

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

def part (key : ι → κ) (k : κ) (x : Fiber ι) : Fiber ι :=
  WithLp.toLp 2 fun i => if key i = k then x i else 0

def Respects (A : Fiber ι →L[ℂ] Fiber ι) (key : ι → κ) : Prop :=
  ∀ k x, A (part key k x) = part key k (A x)

omit [Fintype κ] in
lemma part_apply (key : ι → κ) (k : κ) (x : Fiber ι) (i : ι) :
    part key k x i = if key i = k then x i else 0 := rfl

lemma split_form {A : Fiber ι →L[ℂ] Fiber ι} {key : ι → κ} (h : Respects A key)
    (x : Fiber ι) : ∑ k, quadratic A (part key k x) = quadratic A x := by
  unfold quadratic
  simp only [h _,PiLp.inner_apply,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (key i)]
  · simp [part_apply]
  · intro k _ hk
    simp [part_apply,Ne.symm hk]
  · simp

lemma split_price (key : ι → κ) (x : Fiber ι) (w : κ → ℝ) :
    (∑ k, ‖part key k x‖^2 * w k) = ∑ i, ‖x i‖^2 * w (key i) := by
  simp only [PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (key i)]
  · simp [part_apply]
  · intro k _ hk
    simp [part_apply,Ne.symm hk]
  · simp

omit [Fintype κ] in
lemma cut_mask (key : ι → κ) (k : κ) (x : Fiber ι) (f g : ι → ℝ)
    (h : ∀ i, key i = k → f i = g i) :
    part key k (mask f x) = mask g (part key k x) := by
  ext i
  by_cases hi : key i = k
  · simp [part_apply,mask,hi,h i hi]
  · simp [part_apply,mask,hi]

/-- Empty blocks are assigned price zero. Nonempty blocks use the entire
oscillation, including changes moving more than one particle. -/
def osc (key : ι → κ) (β : ι → ℝ) (k : κ) : ℝ :=
  let pairs := (Finset.univ : Finset (ι × ι)).filter fun p => key p.1 = k ∧ key p.2 = k
  if h : pairs.Nonempty then pairs.sup' h (fun p => |β p.1 - β p.2|) else 0

omit [Fintype κ] in
lemma osc_le {key : ι → κ} {β : ι → ℝ} {k : κ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, key i = k → key j = k → |β i - β j| ≤ a) : osc key β k ≤ a := by
  unfold osc
  dsimp only
  split
  · exact Finset.sup'_le _ _ fun p hp =>
      h _ _ (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2
  · exact ha

omit [Fintype κ] in
lemma le_osc {key : ι → κ} {β : ι → ℝ} {k : κ} {i j : ι}
    (hi : key i = k) (hj : key j = k) : |β i - β j| ≤ osc key β k := by
  have hm : (i,j) ∈ (Finset.univ : Finset (ι × ι)).filter
      (fun p => key p.1 = k ∧ key p.2 = k) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj⟩
  unfold osc
  dsimp only
  rw [dite_eq_left ⟨_,hm⟩]
  exact Finset.le_sup' (fun p : ι × ι => |β p.1 - β p.2|) hm

omit [Fintype κ] in
lemma block_angle (A : Fiber ι →L[ℂ] Fiber ι) (key : ι → κ) (x : Fiber ι)
    (β : ι → ℝ) (k : κ) :
    quadratic A (part key k (mask (fun i => Real.cos (β i)) x)) +
    quadratic A (part key k (mask (fun i => Real.sin (β i)) x)) ≤
    quadratic A (part key k x) + 2 * ‖A‖ * ‖part key k x‖^2 * osc key β k ^ 2 := by
  by_cases h : ∃ i, key i = k
  · obtain ⟨j,hj⟩ := h
    let γ (i : ι) := if key i = k then β i else β j
    have ha : 0 ≤ osc key β k := (abs_nonneg _).trans (le_osc hj hj)
    have hh (i : ι) : |γ i - β j| ≤ osc key β k := by
      unfold γ
      split
      · exact le_osc (by assumption) hj
      · simpa using ha
    rw [cut_mask key k x _ (fun i => Real.cos (γ i)) (by intro i hi; simp [γ,hi]),
      cut_mask key k x _ (fun i => Real.sin (γ i)) (by intro i hi; simp [γ,hi])]
    exact angle_node A _ γ _ _ ha hh
  · push Not at h
    have he (y : Fiber ι) : part key k y = 0 := by ext i; simp [part_apply,h]
    simp [he,quadratic]

theorem node {A : Fiber ι →L[ℂ] Fiber ι} {key : ι → κ} (h : Respects A key)
    (x : Fiber ι) (β : ι → ℝ) :
    quadratic A (mask (fun i => Real.cos (β i)) x) +
    quadratic A (mask (fun i => Real.sin (β i)) x) ≤
    quadratic A x + 2 * ‖A‖ * ∑ i, ‖x i‖^2 * osc key β (key i) ^ 2 := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun k _ => block_angle A key x β k)
  simp only [Finset.sum_add_distrib,split_form h,mul_assoc (2*‖A‖),← Finset.mul_sum] at hb
  rw [← split_price key x (fun k => osc key β k ^ 2)]
  exact hb

variable {σ : Type} [Fintype σ]

def form (A : σ → Fiber ι →L[ℂ] Fiber ι) (R : ℝ) (x : Fiber ι) (θ : ι → ℝ) : ℝ :=
  R^2 * ∑ s, quadratic (A s) (mask θ x)

def price (A : σ → Fiber ι →L[ℂ] Fiber ι) (key : σ → ι → κ) (R : ℝ)
    (x : Fiber ι) (β θ : ι → ℝ) : ℝ :=
  2 * R^2 * ∑ s, ‖A s‖ * ∑ i, ‖mask θ x i‖^2 * osc (key s) β (key s i) ^ 2

lemma nest (x : Fiber ι) (u v : ι → ℝ) :
    mask (fun i => u i * v i) x = mask u (mask v x) := by
  ext i
  simp [mask,mul_assoc]

/-- Lemma 3.3 in conserved blocks for arbitrary complex amplitudes and
an arbitrary finite adaptive tree of angle measurements. -/
theorem tree (A : σ → Fiber ι →L[ℂ] Fiber ι) (key : σ → ι → κ)
    (ha : ∀ s, Respects (A s) (key s)) (T : LabelTree ι) (R : ℝ) (x : Fiber ι) :
    T.leaves (form A R x) (fun _ => 1) ≤
    form A R x (fun _ => 1) + T.nodes (price A key R x) (fun _ => 1) := by
  apply LabelTree.iterate
  intro β θ
  unfold form price
  rw [nest x (fun i => Real.cos (β i)) θ, nest x (fun i => Real.sin (β i)) θ]
  have H := Finset.sum_le_sum (s := Finset.univ) fun s _ => node (ha s) (mask θ x) β
  simp only [Finset.sum_add_distrib,mul_assoc (2:ℝ),← Finset.mul_sum] at H
  linarith only [mul_le_mul_of_nonneg_left H (sq_nonneg R)]
end Blocks

end FixedU
