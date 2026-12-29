-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SameBond
public import FixedU.UniformRotation
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {ψ : Vec d L}

lemma projected_tJ (G : SimpleGraph (V d L)) [DecidableRel G.Adj] (J : ℝ)
    (hp : ψ ∈ projectedSpace (V d L)) : tJOp G J ψ ∈ projectedSpace (V d L) := by
  rw [tJOp,LinearMap.sub_apply,LinearMap.smul_apply]
  apply Submodule.sub_mem
  · intro X hx
    simp [Module.End.mul_apply,projectionOp,hx]
  · apply Submodule.smul_mem
    simp only [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro x _
    apply Submodule.sum_mem
    intro y _
    split
    · exact singletOp_mem_projectedSpace x y hp
    · exact Submodule.zero_mem _

theorem same_bond (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : SameBond d L U := by
  intro ψ hp
  let G := torusGraph d.toNat L
  have he : total (keep 2 (second d L U)) ψ = tJOp G (exchangeJ U) ψ := by
    rw [total,LinearMap.sum_apply]
    simp_rw [small_coefficient U _ hp]
    rw [Finset.sum_sub_distrib,← Finset.smul_sum,← LinearMap.sum_apply,
      ← LinearMap.sum_apply,vZero_on_projected hp,← total,singletTerm_total]
    unfold G tJOp
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,zero_div,Complex.ofReal_zero,
      zero_smul,sub_zero]
  rw [compress,Module.End.mul_apply,Module.End.mul_apply,projectionOp_eq_self hp,he,
    projectionOp_eq_self (projected_tJ G _ hp)]

/-- Only the choice of a common nearest-neighbor polynomial is needed
here. The two-bond matrix elements are computed directly on Fock space. -/
def BondRecipe (d : Dim) : Prop :=
  ∀ U : ℝ, ∃ Q : Series d, Shapes Q ∧ ∀ L : ℕ, ∀ [NeZero L],
    6 < L → IsEvenTorusSize L → Agrees Q (second d L U)

theorem bonds_of_recipe (hr : BondRecipe d) : Bonds d := by
  refine ⟨8192,by norm_num,?_⟩
  filter_upwards [radius_growth d,eventually_gt_atTop (0:ℝ)] with U hR hu
  obtain ⟨Q,hQ,ha⟩ := hr U
  refine ⟨Q,hQ,?_⟩
  intro L inst hL ht
  exact ⟨ha L (by omega) ht,same_bond d L U,cross_bond d L U hu⟩

end BeforeCut

end FixedU
