-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.TreeNode
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology

variable {ι : Type} [Fintype ι]

def diagOp (a : ι → ℝ) : Fiber ι →L[ℂ] Fiber ι :=
  LinearMap.toContinuousLinearMap
    { toFun := mask a
      map_add' := by intro x y; ext i; simp [mask, mul_add]
      map_smul' := by intro z x; ext i; simp [mask]; ring }

lemma diag_apply (a : ι → ℝ) (x : Fiber ι) (i : ι) :
    diagOp a x i = (a i : ℂ) * x i := rfl

lemma diag_mul (a b : ι → ℝ) (x : Fiber ι) :
    diagOp a (diagOp b x) = diagOp (fun i => a i * b i) x := by
  ext i
  simp [diag_apply, mul_assoc]

lemma diag_le (a : ι → ℝ) (x : Fiber ι) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |a i| ≤ r) : ‖diagOp a x‖ ≤ r * ‖x‖ := mask_le x a hr h

def withinWindow (a : ι → ℝ) (r : ℝ) (i : ι) : ℝ := if |a i| ≤ r then 1 else 0
def beyondWindow (a : ι → ℝ) (r : ℝ) (i : ι) : ℝ := if |a i| ≤ r then 0 else 1

lemma trunc_le (a : ι → ℝ) (r : ℝ) (x : Fiber ι) :
    ‖diagOp (withinWindow a r) x‖ ≤ ‖x‖ := by
  simpa using diag_le (withinWindow a r) x zero_le_one (by
    intro i; unfold withinWindow; split <;> norm_num)

lemma trunc_split (a : ι → ℝ) (R : ℝ) (x : Fiber ι) :
    diagOp (withinWindow a R) x + diagOp (beyondWindow a R) x = x := by
  ext i
  simp only [PiLp.add_apply,diag_apply,withinWindow,beyondWindow]
  split <;> simp

/-- If the operator moves the charge by at most δ in norm, the piece
taking charges outside [-R,R] into [-r,r] has norm at most δ/(R-r).
The two-sided window needs only one commutator bound. -/
theorem leakage (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) {r R δ : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hδ : 0 ≤ δ)
    (hc : ∀ x, ‖A (diagOp a x) - diagOp a (A x)‖ ≤ δ * ‖x‖) :
    ‖(diagOp (withinWindow a r)).comp (A.comp (diagOp (beyondWindow a R)))‖ ≤ δ / (R-r) := by
  let P := diagOp (withinWindow a r)
  let Q := diagOp (beyondWindow a R)
  let T := P.comp (A.comp Q)
  let B := diagOp (fun i => beyondWindow a R i / a i)
  have hr0 := hr.trans_lt hR
  have hB (x : Fiber ι) : ‖B x‖ ≤ R⁻¹ * ‖x‖ := by
    apply diag_le _ _ (by positivity)
    intro i
    unfold beyondWindow
    split
    · simpa using (inv_nonneg.mpr hr0.le)
    · rename_i hi
      rw [one_div, abs_inv]
      simpa only [one_div] using one_div_le_one_div_of_le hr0 (not_le.mp hi).le
  have hQB (x : Fiber ι) : Q (B x) = B x := by
    ext i
    simp only [Q,B,diag_apply,beyondWindow]
    split <;> simp
  have hAB (x : Fiber ι) : diagOp a (B x) = Q x := by
    ext i
    simp only [B,Q,diag_apply,beyondWindow]
    split
    · simp
    · rename_i hi
      have hi0 := abs_pos.mp (hr0.trans (not_le.mp hi))
      simp [hi0]
  have hP (x : Fiber ι) : ‖P (diagOp a x)‖ ≤ r * ‖P x‖ := by
    have eq : P (diagOp a x) = diagOp (fun i => withinWindow a r i * a i) (P x) := by
      ext i
      simp only [P,diag_apply,withinWindow]
      split <;> simp
    rw [eq]
    apply diag_le _ _ hr
    intro i
    unfold withinWindow
    split <;> simp [*]
  have hT : ‖T‖ ≤ (δ + r * ‖T‖) * R⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have h1 := (trunc_le a r _).trans (hc (B x))
    have h2 := T.le_opNorm (B x)
    change ‖P (A (Q (B x)))‖ ≤ _ at h2
    rw [hQB] at h2
    rw [hAB, map_sub] at h1
    have ht := norm_le_norm_sub_add (P (A (Q x))) (P (diagOp a (A (B x))))
    calc
      ‖T x‖ ≤ δ * ‖B x‖ + r * (‖T‖ * ‖B x‖) :=
        ht.trans (add_le_add h1 ((hP _).trans (mul_le_mul_of_nonneg_left h2 hr)))
      _ = (δ + r * ‖T‖) * ‖B x‖ := by ring
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB x) (by positivity)
  rw [← div_eq_mul_inv, le_div_iff₀ hr0] at hT
  change ‖T‖ ≤ _
  rw [le_div_iff₀ (sub_pos.mpr hR)]
  linarith

theorem window_mass (a : ι → ℝ) (r : ℝ) (x : Fiber ι) :
    ‖diagOp (withinWindow a r) x‖^2 = ∑ i, if |a i| ≤ r then ‖x i‖^2 else 0 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [diag_apply, withinWindow]
  split <;> simp

theorem window_transfer (A : Fiber ι →L[ℂ] Fiber ι) (a : ι → ℝ) {r R δ : ℝ}
    (hr : 0 ≤ r) (hR : r < R) (hδ : 0 ≤ δ)
    (ha : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hc : ∀ x, ‖A (diagOp a x) - diagOp a (A x)‖ ≤ δ * ‖x‖) (x : Fiber ι) :
    (∑ i, if |a i| ≤ r then ‖A x i‖^2 else 0) ≤
    2 * (∑ i, if |a i| ≤ R then ‖x i‖^2 else 0) + 2 * (δ / (R-r) * ‖x‖)^2 := by
  rw [← window_mass, ← window_mass]
  have hle := (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right (leakage A a hr hR hδ hc) (norm_nonneg _))
  have hnear := (trunc_le a r _).trans (ha (diagOp (withinWindow a R) x))
  have hh : ‖diagOp (withinWindow a r) (A x)‖ ≤
      ‖diagOp (withinWindow a R) x‖ + δ / (R-r) * ‖x‖ := by
    conv_lhs => rw [← trunc_split a R x, map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add hnear hle)
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
    sq_nonneg (‖diagOp (withinWindow a R) x‖ - δ / (R-r) * ‖x‖)]

end FixedU
