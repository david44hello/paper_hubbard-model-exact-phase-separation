-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Removal
public import FixedU.TwoBonds
public import FixedU.SameBond
public import ExactHubbard.PairRecipe
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
namespace Pair
variable {d : Dim} {L : ℕ} [NeZero L] {S : SetOfSites d L} {ψ : Vec d L}

def clean (S : SetOfSites d L) (ψ : Vec d L) : Prop :=
  ∀ X, ψ X ≠ 0 → ∀ x ∈ S, ¬ ((x,0) ∈ X ∧ (x,1) ∈ X)

lemma clean_of_zero (h : localDoublons (d := d) S ψ = 0) : clean (d := d) S ψ := by
  intro X hX x hx hd
  have he : localDoublons (d := d) S ψ X = 0 := by rw [h]; rfl
  rw [localDoublons_apply] at he
  have ht : 0 < (S ∩ FixedU.doublons (d := d) X).card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩⟩
  exact (Nat.cast_ne_zero.mpr ht.ne') ((mul_eq_zero.mp he).resolve_right hX)

lemma filled_of_zero (h : localVacancies (d := d) S ψ = 0) :
    Perturbation.noVacancy (d := d) S ψ := by
  intro X hX x hx
  by_contra! hn
  have he : localVacancies (d := d) S ψ X = 0 := by rw [h]; rfl
  rw [localVacancies_apply] at he
  have ht : 0 < (S ∩ vacant (d := d) X).card :=
    Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hn 0,hn 1⟩⟩⟩
  exact (Nat.cast_ne_zero.mpr ht.ne') ((mul_eq_zero.mp he).resolve_right hX)

/-- Extend a local identity from the projected space by splitting off
one exterior double occupancy at a time. Outside commutation preserves
the identity when that electron is restored. -/
theorem extend {A : Op d L} (ho : OutsideCommute S A)
    (hz : ∀ φ ∈ projectedSpace (V d L), Perturbation.noVacancy (d := d) S φ → A φ = 0)
    (hD : localDoublons (d := d) S ψ = 0) (hH : localVacancies (d := d) S ψ = 0) :
    A ψ = 0 := by
  suffices h : ∀ T : SetOfSites d L, ∀ φ : Vec d L, clean (d := d) S φ →
      clean (d := d) Tᶜ φ → Perturbation.noVacancy (d := d) S φ → A φ = 0 by
    exact h (Finset.univ \ S) ψ (clean_of_zero hD)
      (by
        rw [show (Finset.univ \ S)ᶜ = S by ext; simp]
        exact clean_of_zero hD) (filled_of_zero hH)
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro φ _ hc hv
    refine hz φ ?_ hv
    intro X hn
    by_contra hX
    exact hn (fun x => hc X hX x (by simp))
  | @insert x T hx ih =>
    intro φ hS hT hv
    by_cases hxs : x ∈ S
    · apply ih φ hS _ hv
      intro X hX y hy
      by_cases he : y = x
      · subst y; exact hS X hX _ hxs
      · exact hT X hX y (by simp [he, Finset.mem_compl.mp hy])
    have hrest : A (Remove.rest (d := d) x φ) = 0 := by
      have hr (X) (hn : Remove.rest (d := d) x φ X ≠ 0) :
          φ X ≠ 0 ∧ ¬ ((x,0) ∈ X ∧ (x,1) ∈ X) := by
        rw [Remove.rest, PiLp.sub_apply, double_apply (d := d)] at hn
        split at hn
        · simp at hn
        · simpa using And.intro hn (by assumption : ¬ ((x,0) ∈ X ∧ (x,1) ∈ X))
      apply ih _ (fun X hX => hS X (hr X hX).1) _ (fun X hX => hv X (hr X hX).1)
      intro X hX y hy
      by_cases he : y = x
      · subst y; exact (hr X hX).2
      · exact hT X (hr X hX).1 y (by simp [he, Finset.mem_compl.mp hy])
    have hf : A (removeDown x φ) = 0 := by
      have hr (X) (hn : removeDown x φ X ≠ 0) :
          φ (insert (x,1) X) ≠ 0 ∧ (x,1) ∉ X := by
        rw [removeDown_apply] at hn
        split at hn
        · rename_i hp
          exact ⟨right_ne_zero_of_mul hn,hp.2⟩
        · contradiction
      apply ih
      · intro X hX y hy hboth
        exact hS _ (hr X hX).1 y hy
          ⟨Finset.mem_insert_of_mem hboth.1, Finset.mem_insert_of_mem hboth.2⟩
      · intro X hX y hy hboth
        by_cases he : y = x
        · subst y; exact (hr X hX).2 hboth.2
        exact hT _ (hr X hX).1 y (by simp [he, Finset.mem_compl.mp hy])
          ⟨Finset.mem_insert_of_mem hboth.1, Finset.mem_insert_of_mem hboth.2⟩
      · intro X hX y hy
        obtain ⟨σ,hσ⟩ := hv _ (hr X hX).1 y hy
        exact ⟨σ,(Finset.mem_insert.mp hσ).resolve_left fun he =>
          hxs ((Prod.mk.inj he).1 ▸ hy)⟩
    have hc : Commute A (LinearMap.adjoint (removeDown (d := d) x)) := by
      rw [adjoint_removeDown]
      exact (ho.doubleOp hxs).mul_right (ho x hxs 1).2
    have hd : A (doubleOp x φ) = 0 := by
      rw [← adjoint_removeDown_mul_self,Module.End.mul_apply,
        ← Module.End.mul_apply A, hc.eq, Module.End.mul_apply,hf,map_zero]
    rwa [Remove.rest,map_sub,hd,sub_zero] at hrest

lemma core_zero {U : ℝ} (h : 2 < S.card) : core d L U S = 0 := by
  have hn : ¬IsBond S := fun he => h.ne' (card_bond he)
  rw [core,Pi.sub_apply,Pi.smul_apply,singletTerm_zero hn,(zero_large h).1,smul_zero,sub_zero]

lemma second_zero {U : ℝ} (h : 3 < S.card) : second d L U S = 0 := by
  have hh := congrFun (keep_second (d := d) (L := L) (r := 3) le_rfl U) S
  simpa [keep,not_le.mpr h] using hh.symm

lemma short_zero (U : ℝ) (h : OutsideCommute S ((second d L U - core d L U) S))
    (hD : localDoublons (d := d) S ψ = 0) (hH : localVacancies (d := d) S ψ = 0) :
    (second d L U - core d L U) S ψ = 0 := by
  refine extend h ?_ hD hH
  intro φ hp hv
  rw [Pi.sub_apply,LinearMap.sub_apply,sub_eq_zero]
  by_cases hs : S.card ≤ 2
  · simpa only [keep,ite_eq_left hs,core,Pi.sub_apply,Pi.smul_apply,LinearMap.sub_apply,
      LinearMap.smul_apply] using small_coefficient U S hp
  rw [core_zero (lt_of_not_ge hs)]
  by_cases hl : 3 < S.card
  · rw [second_zero hl]
  have h3 : S.card = 3 := by omega
  have hz : bracket plus minus S φ = 0 := by
    rw [bracket,LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun F _ => ?_
    split
    · rename_i he
      exact cross_zero h3 he.1 hp hv
    · rfl
  rw [second,Pi.add_apply,Pi.smul_apply,(zero_large (lt_of_not_ge hs)).1,
    zero_add,LinearMap.smul_apply,hz,smul_zero]
  rfl

end Pair

end ExactHubbard
