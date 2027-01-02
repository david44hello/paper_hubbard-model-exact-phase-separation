-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ProbeInduction
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys NormedSpace
namespace BeforeCut
variable {d : Dim} {L N j : ℕ} [NeZero L] {U C c κ K : ℝ} {W : Family d L}

def adjustment (U : ℝ) (W : Family d L) (N : ℕ) := shifted U W (N+1) - W

namespace Room
variable (h : Room d U C N)
include h

lemma probe_action (hw : Local W) (hs : Hermitian W) (hj : j ≤ N) :
    clTotal (shifted U W (j+1)) * productAt d L U j =
      productAt d L U j * clTotal W := by
  have hstep (i : ℕ) (hi : i ≤ N) :
      clTotal (shifted U W (i+1)) * factor d L U i =
        factor d L U i * clTotal (shifted U W i) := by
    obtain ⟨h0,hk,hr⟩ := h.probe_small L hi
    exact move_action (h.gen_supported L hi)
      (h.probes hw hs (hi.trans (Nat.le_succ _))).loc h0 hk hr
  induction j with
  | zero => exact hstep 0 hj
  | succ j ih =>
    rw [product_step,← mul_assoc,hstep _ hj,mul_assoc,ih (by omega),mul_assoc]

theorem adjusted (hw : Local W) (hs : Hermitian W) :
    total (adjustment U W N) = conjugate (h.Y L) (total W) - total W := by
  rw [adjustment,total]
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]
  change total (shifted U W (N+1)) - total W = _
  congr 1
  apply LinearMap.ext
  intro ψ
  have hx := DFunLike.congr_fun (h.probe_action hw hs le_rfl) ((h.Y L).symm ψ)
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← h.Y_apply ((h.Y L).symm ψ),
    (h.Y L).apply_symm_apply] at hx
  exact hx

theorem probe_bound (hw : Local W) (hs : Hermitian W) (hκ : κ ≤ 1/8) (hk : 6144*C ≤ K) :
    Local (adjustment U W N) ∧ Hermitian (adjustment U W N) ∧
    (Covariant W → Covariant (adjustment U W N)) ∧
    total (adjustment U W N) = conjugate (h.Y L) (total W) - total W ∧
    weight κ (adjustment U W N) ≤ K/U * weight 2 W := by
  have p := h.probes hw hs (le_refl (N+1))
  refine ⟨p.loc.diff hw,p.symm.diff hs,fun ht => (p.trans ht).diff ht,h.adjusted hw hs,?_⟩
  have hu := h.positive
  have hc := h.one
  have hn := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 6144*C/U)
    (shrink_nn (N+1))) (weight_nn 2 W)
  refine (weight_mono hκ _).trans (((le_add_of_nonneg_right hn).trans p.drift).trans ?_)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hu.le) (weight_nn _ _)

/-- Finite periodic CAR rotation. All local and probe bounds are uniform
in the torus. The common recipe is a separate compatibility statement. -/
theorem finite_dressing (L : ℕ) [NeZero L] (hc : c ≤ Real.log 2/2)
    (hk : 6144*C ≤ K) (hk' : 2383872*C^3 ≤ K) (hκ : κ ≤ 1/8) :
    Dressed (h.Y L) (diag (after d L U N)) (high (after d L U N)) U c K κ N := by
  apply h.dressing L hc (by linarith [h.one]) hk' (by linarith)
  intro W hw hs
  obtain ⟨hl,hm,_,he,hb⟩ := h.probe_bound hw hs hκ hk
  exact ⟨adjustment U W N,hl,hm,he,hb⟩

end Room
end BeforeCut

end FixedU
