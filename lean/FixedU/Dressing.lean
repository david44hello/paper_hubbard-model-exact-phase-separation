-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Unitary
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L N j : ℕ} [NeZero L] {U C c K κ : ℝ}

lemma expo_floor (hj : j ≤ N) : 1/2 ≤ expo N j := by
  cases j with
  | zero => rw [expo]; norm_num
  | succ j => exact radius_ge (Nat.le_of_succ_le hj)

lemma log_floor (hj : j ≤ N) (hc : c ≤ Real.log 2 / 2) :
    c / Real.log ((j:ℝ)+2) ≤ expo N j := by
  have h2 : (2:ℝ) ≤ (j:ℝ)+2 := by simp
  have h0 := Real.log_pos (by linarith : (1:ℝ) < (j:ℝ)+2)
  apply le_trans _ (expo_floor hj)
  rw [div_le_iff₀ h0]
  linarith only [hc,Real.log_le_log (by norm_num) h2]

namespace Room
variable (h : Room d U C N)
include h

theorem chain (L : ℕ) [NeZero L] (hc : c ≤ Real.log 2/2) (hk : 4*C ≤ K) :
    Generators (h.Y L) U c K N := by
  refine ⟨genAt d L U,expo N,gen_first _ _ _,rfl,?_⟩
  intro i hi
  have hr := h.regular_input L (hi.trans (Nat.le_succ _))
  exact ⟨(hr.support.generate U).locality,generator_covariant hr.trans _,
    generator_skew hr.symm,log_floor hi hc,(h.genBound L hi).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk h.positive.le) (by positivity))⟩

/-- Conjugation already has the required uncut diagonal, off-diagonal
and locality estimates. The last premise concerns the separate action
on arbitrary probes. -/
theorem dressing (L : ℕ) [NeZero L] (hc : c ≤ Real.log 2/2) (hk : 4*C ≤ K)
    (hk' : 2383872*C^3 ≤ K) (hκ : κ ≤ 1/4)
    (hp : ∀ W : Family d L, Local W → Hermitian W → ∃ X : Family d L,
      Local X ∧ Hermitian X ∧ total X = conjugate (h.Y L) (total W) - total W ∧
        weight κ X ≤ K / U * weight 2 W) :
    Dressed (h.Y L) (diag (after d L U N)) (high (after d L U N)) U c K κ N := by
  have r := h.regular_after L (le_refl N)
  refine ⟨h.chain L hc hk,fun k ψ => h.Y_preserves ψ k,
    fun t _ hu => h.Y_shifts t hu,
    ⟨r.support.diagonal.locality,r.support.off.locality,r.symm.diagonal,r.symm.high,
      r.trans.diag,r.trans.diff r.trans.diag⟩,fun S => commute_localDoublons_pinchDoublons _ _,
    ?_,h.Y_conjugate L,?_,?_,?_,hp⟩
  · intro S
    change diag (high (after d L U N)) S = 0
    rw [high,map_sub,diag_diag,sub_self]
    rfl
  · apply (diag_bound _ _).trans
    have hh := hκ.trans ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans (radius_ge (le_refl N)))
    apply (weight_mono hh _).trans
    linarith only [(h.stage L (le_refl N)).bulk,(h.price N).1,h.one,hk]
  · exact (weight_mono hκ _).trans (h.final_high L)
  · exact (weight_mono hκ _).trans ((h.final_error L).trans
      (div_le_div_of_nonneg_right hk' (sq_nonneg U)))

end Room
end BeforeCut

end FixedU
