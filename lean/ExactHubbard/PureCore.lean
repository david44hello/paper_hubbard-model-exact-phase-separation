-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SiteBounds
public import FixedU.BondProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U : ℝ}

def plain (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Rotation d L :=
  ⟨LinearIsometryEquiv.refl ℂ _,total (Pair.core d L U)⟩

lemma plain_on_projected (U : ℝ) {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    (plain d L U).W ψ = tJOp (torusGraph d.toNat L) (exchangeJ U) ψ := by
  change total (Pair.core d L U) ψ = _
  rw [Pair.core,Assemble.sub_total,LinearMap.sub_apply]
  have he : total (((exchangeJ U/2:ℝ):ℂ) • (singletTerm : Family d L)) =
      ((exchangeJ U/2:ℝ):ℂ) • total (singletTerm : Family d L) := by
    simp [total,Finset.smul_sum]
  rw [he,singletTerm_total]
  change (∑ S : SetOfSites d L, vZeroTerm S) ψ - _ = _
  rw [vZero_on_projected hp]
  simp only [tJOp,LinearMap.sub_apply,LinearMap.smul_apply,zero_div,Complex.ofReal_zero,
    zero_smul,sub_zero]

lemma plain_projected (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) :
    (plain d L U).Projected U (Perturbation.zero d) := by
  intro ψ hp
  rw [plain_on_projected U hp]
  simp [Perturbation.ham,Perturbation.total,Perturbation.term,Perturbation.first,
    Perturbation.rest,Perturbation.zero,compress,localTerm]

def pairConst (d : Dim) := 4 * shortFactor d 34

lemma plain_local (hl : 3 ≤ L) (hu : 4 ≤ U) :
    LocalDecomposition (plain d L U).W (Pair.core d L U) (pairConst d) := by
  have hc (S : SetOfSites d L) : LocalOn S (Pair.core d L U S) := by
    by_cases ha : S.card < L
    · rw [Pair.core_agrees U (by omega) S ha]
      exact LocalOn.of_recipe _ _
    · rw [Pair.core_zero (by omega)]
      exact .zero
  refine ⟨rfl,Pair.core_symm d L U,fun S => (hc S).outside,fun S => (hc S).electrons,?_,?_⟩
  · intro S
    rw [Pair.core,Pi.sub_apply,Pi.smul_apply]
    refine (localDecomposition_vZero_explicit.doublons S).sub_left (Commute.smul_left ?_ _)
    rw [commute_localDoublons_iff]
    intro k
    unfold singletTerm
    refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
    split
    · exact Pair.all_projectors x y S k
    · exact Commute.zero_left _
  intro x
  have hu' : 0 < U := by linarith
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu'
  have hj' : exchangeJ U ≤ 1 := (div_le_one hu').mpr hu
  have hmass := Full.core_mass hj hl x
  have hbound : shortFactor d (8+26*exchangeJ U) ≤ shortFactor d 34 :=
    mul_le_mul_of_nonneg_left (by linarith only [hj']) (by positivity)
  refine le_trans (b := 2 * Full.siteMass (Pair.core d L U) x) ?_
    (by unfold pairConst; linarith only [hmass,hbound])
  rw [Full.siteMass,Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  split
  · by_cases h : 2 < S.card
    · simp [Pair.core_zero h,onorm]
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_gt h) (onorm_nonneg _)
  · simp

lemma plain_lower (hl : 3 ≤ L) (hu : 4 ≤ U) (hbig : 4 * pairConst d ≤ U)
    {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L} (hψ : ψ ∈ sectorH d L h)
    (hn : ‖ψ‖ = 1) :
    torusF d L U h + U / 2 * expect (D d L) ψ ≤ expect ((plain d L U).K U) ψ := by
  have hloc := plain_local (d := d) hl hu
  have hc := Rotation.all_vectors hbig (plain_projected d L U)
    ((plain d L U).removal_of_local hloc) hloc.commute_D hh ψ hψ
  have heq : (Perturbation.zero d).F (exchangeJ U) L h = torusF d L U h := by
    simp [Perturbation.F,Perturbation.ham,Perturbation.total,Perturbation.term,Perturbation.first,
      Perturbation.rest,Perturbation.zero,compress,localTerm]
    rfl
  simpa only [hn,one_pow,mul_one,heq] using hc

end ExactHubbard.Leaf
