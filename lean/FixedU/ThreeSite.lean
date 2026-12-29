-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.RecipeSupport
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys HubbardSurface
namespace BeforeCut
variable {d : Dim} {L n r : ℕ} [NeZero L] {P Q : Series d}
  {A B : Family d L} {U c C C₀ κ : ℝ} {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L}

/-- Separate the one-bond and two-bond calculations. These predicates
are independent of the unitary construction and its error estimates. -/
def SameBond (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Prop :=
  ∀ ψ ∈ projectedSpace (V d L),
    compress (d := d) (total (keep 2 (second d L U))) ψ =
      tJOp (torusGraph d.toNat L) (exchangeJ U) ψ

def CrossBond (d : Dim) (L : ℕ) [NeZero L] (U C₀ : ℝ) : Prop :=
  ∀ S : SetOfSites d L, S.card = 3 →
    onorm (d := d) (compress (d := d) (second d L U S)) ≤ C₀ * exchangeJ U ∧
    ∀ ψ ∈ projectedSpace (V d L), Perturbation.noVacancy (d := d) S ψ →
      compress (d := d) (second d L U S) ψ = 0

def model (r : ℕ) (P Q : Series d) : Perturbation d :=
  ⟨r,Q 3,remainderRecipe r P Q⟩

lemma three_eq (hQ : Shapes Q) (hb : Agrees Q (second d L U)) (hL : 3 < L)
    (S : SetOfSites d L) :
    localTerm (Q 3) S = if S.card = 3 then second d L U S else 0 := by
  split
  · rename_i h
    have he := hb S (h.trans_lt hL)
    rwa [h,eq_comm] at he
  · exact grade_zero hQ hL S (by assumption)

lemma split_second (hQ : Shapes Q) (hb : Agrees Q (second d L U)) (hL : 3 < L) :
    total (second d L U) =
    total (keep 2 (second d L U)) + ∑ S : SetOfSites d L, localTerm (Q 3) S := by
  rw [total,total,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [three_eq hQ hb hL, keep]
  split_ifs with ha hb' hb'
  · omega
  · simp
  · simp
  · simp [second_large U (by omega : 3 < S.card)]

lemma Dressed.projected (hd : Dressed Y A B U c C κ n) (hP : Shapes P)
    (hQ : Shapes Q) (ha : Agrees P A) (hb : Agrees Q (second d L U))
    (hr : 3 ≤ r) (hL : r < L) (hs : SameBond d L U) :
    (cutRotation Y A r).Projected U (model r P Q) := by
  intro ψ hp
  rw [hd.compressed hr hp,split_second hQ hb (hr.trans_lt hL),compress_add,
    LinearMap.add_apply,hs ψ hp,compress_sum]
  rw [Perturbation.ham,LinearMap.add_apply,Perturbation.total]
  simp only [Perturbation.term,Perturbation.first,Perturbation.rest,model,
    remainder_local hP hQ ha hb hL,Finset.sum_add_distrib,LinearMap.add_apply,add_assoc]

lemma first_control (hQ : Shapes Q) (hb : Agrees Q (second d L U))
    (hr : 3 ≤ r) (hL : r < L) (h0 : 0 ≤ C₀) (hU : 0 < U)
    (hx : CrossBond d L U C₀) (P : Series d) (S : SetOfSites d L) :
    ((model r P Q).first S).IsSymmetric ∧
    ((model r P Q).first S ≠ 0 → Perturbation.Supported (d := d) (min 3 r) S) ∧
    onorm (d := d) ((model r P Q).first S) ≤ C₀ * exchangeJ U ∧
    ∀ ψ ∈ projectedSpace (V d L), Perturbation.noVacancy (d := d) S ψ →
      (model r P Q).first S ψ = 0 := by
  unfold Perturbation.first model
  dsimp only
  rw [three_eq hQ hb (hr.trans_lt hL)]
  by_cases h : S.card = 3
  · rw [ite_eq_left h]
    refine ⟨compress_symm (second_symm d L U S),?_,hx S h⟩
    intro hne
    exact ⟨by omega,support_of_agrees hQ hb (by omega) (by
      intro ht; exact hne (by simp [ht,compress]))⟩
  · rw [ite_eq_right h]
    have hp : 0 ≤ C₀ * exchangeJ U := mul_nonneg h0 (div_pos (by norm_num) hU).le
    simp [compress,onorm,hp,LinearMap.IsSymmetric.zero]

end BeforeCut

end FixedU
