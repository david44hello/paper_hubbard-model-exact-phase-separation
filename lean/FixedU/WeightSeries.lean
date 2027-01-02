-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.StepWeight
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {T : ℕ → Family d L} {κ c : ℝ}

def familySum (T : ℕ → Family d L) : Family d L := fun S =>
  (∑' i, LinearMap.toContinuousLinearMap (T i S)).toLinearMap

def SumsTo (T : ℕ → Family d L) (B : Family d L) :=
  ∀ S, HasSum (fun i => LinearMap.toContinuousLinearMap (T i S))
    (LinearMap.toContinuousLinearMap (B S))

lemma SumsTo.unique {A B : Family d L} (h : SumsTo T A) (k : SumsTo T B) : A = B := by
  funext S
  exact LinearMap.toContinuousLinearMap.injective ((h S).unique (k S))

lemma SumsTo.total {A : Family d L} (h : SumsTo T A) :
    HasSum (fun i => clTotal (T i)) (clTotal A) := by
  simp only [clTotal,BeforeCut.total,map_sum]
  exact hasSum_sum fun S _ => h S

lemma SumsTo.drop {A : Family d L} (h : SumsTo T A) (j : ℕ) :
    SumsTo (fun i => T (i+j)) (A - ∑ i ∈ Finset.range j, T i) := by
  intro S
  simp only [Pi.sub_apply,Finset.sum_apply,map_sub,map_sum]
  exact (hasSum_nat_add_iff' j).mpr (h S)

lemma weight_sum {ι : Type} (κ : ℝ) (s : Finset ι) (f : ι → Family d L) :
    weight κ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, weight κ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine Finset.sup'_le _ _ fun x _ => ?_
    simp [onorm]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (weight_add _ _ _).trans (add_le_add le_rfl ih)

lemma SumsTo.bound {A : Family d L} (h : SumsTo T A) {b : ℕ → ℝ}
    (hs : HasSum b c) (hb : ∀ i, weight κ (T i) ≤ b i) : weight κ A ≤ c := by
  refine Finset.sup'_le _ _ fun x _ => ?_
  let f := fun (s : Finset ℕ) (S : SetOfSites d L) =>
    if x ∈ S then Real.exp (κ*S.card) * onorm (d := d) ((∑ i ∈ s, T i) S) else 0
  have hlim (S : SetOfSites d L) : Tendsto (fun s => f s S) atTop
      (𝓝 (if x ∈ S then sizeCost κ A S else 0)) := by
    by_cases hx : x ∈ S
    · simp only [f,hx,ite_true,sizeCost,onorm,Finset.sum_apply,map_sum]
      exact (h S).norm.const_mul _
    · simp [f,hx]
  have hsum := tendsto_finsetSum Finset.univ (fun S _ => hlim S)
  exact le_of_tendsto_of_tendsto' hsum hs fun s =>
    (weight_at (weight_sum κ s T) x).trans (Finset.sum_le_sum fun i _ => hb i)

lemma norm_control (hκ : 0 ≤ κ) {A : Family d L} (ha : A ∅ = 0) (S : SetOfSites d L) :
    onorm (d := d) (A S) ≤ weight κ A := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simpa only [ha,onorm,map_zero,norm_zero] using weight_nn κ A
  let p := fun R : SetOfSites d L => if x ∈ R then sizeCost κ A R else 0
  have hn (R : SetOfSites d L) (_ : R ∈ Finset.univ) : 0 ≤ p R := by
    unfold p; split <;> [exact size_nonneg _ _ _; exact le_rfl]
  have h := Finset.single_le_sum hn (Finset.mem_univ S)
  rw [show p S = sizeCost κ A S from ite_eq_left hx] at h
  have ht : onorm (d := d) (A S) ≤ sizeCost κ A S :=
    le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))
  exact ht.trans (h.trans (weight_at le_rfl x))

lemma series_of_bound (hκ : 0 ≤ κ) (h0 : ∀ i, T i ∅ = 0) {b : ℕ → ℝ}
    (hs : Summable b) (hb : ∀ i, weight κ (T i) ≤ b i) :
    SumsTo T (familySum T) := by
  let : CompleteSpace (Vec d L →L[ℂ] Vec d L) := clm_complete (Vec d L)
  intro S
  let f := fun i => LinearMap.toContinuousLinearMap (T i S)
  have hsum : Summable f := Summable.of_norm_bounded hs (fun i =>
    (norm_control hκ (h0 i) S).trans (hb i))
  have he : LinearMap.toContinuousLinearMap (familySum T S) = ∑' i, f i := by
    apply ContinuousLinearMap.ext
    intro ψ
    rfl
  rw [he]
  exact hsum.hasSum

end BeforeCut

end FixedU
