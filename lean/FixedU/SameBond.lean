-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PairSupport
public import FixedU.ReturnBond
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {ψ : Vec d L}

theorem small_coefficient (U : ℝ) (S : SetOfSites d L) (hp : ψ ∈ projectedSpace (V d L)) :
    keep 2 (second d L U) S ψ =
      vZeroTerm S ψ - ((exchangeJ U/2:ℝ):ℂ) • singletTerm S ψ := by
  by_cases hs : S.card ≤ 2
  · rw [keep,ite_eq_left hs,second,Pi.add_apply,Pi.smul_apply,LinearMap.add_apply,
      LinearMap.smul_apply,small_bracket hs,LinearMap.sub_apply,Module.End.mul_apply,
      Module.End.mul_apply,minus_projected hp,map_zero,zero_sub]
    by_cases h : IsBond S
    · obtain ⟨x,y,ha,rfl⟩ := h
      rw [pair_return ha hp,singletTerm_bond ha,LinearMap.add_apply]
      unfold exchangeJ
      push_cast
      simp only [div_eq_mul_inv]
      module
    · simp [singletTerm_zero h,plus_zero h]
  · have hn : ¬IsBond S := fun h => hs (card_bond h).le
    simp [keep,hs,(zero_large (not_le.mp hs)).1,singletTerm_zero hn]

end BeforeCut

end FixedU
