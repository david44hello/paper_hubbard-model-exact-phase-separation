-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemovalSum
public import FixedU.Incidence
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

private lemma local_defects_eq_zero (S : SetOfSites d L) (χ : Vec d L)
    (hd : ∀ x ∈ S, doubleOp x χ = 0)
    (he : ∀ x ∈ S, emptyOp x χ = 0) :
    localDoublons (d := d) S χ = 0 ∧
      localVacancies (d := d) S χ = 0 := by
  constructor
  · change (∑ x ∈ S, doubleOp x) χ = 0
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero hd
  · change (∑ x ∈ S, emptyOp x) χ = 0
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero he

private lemma defect_free_restriction (S : SetOfSites d L) (ψ : Vec d L) :
    ∃ χ : Vec d L,
      localDoublons (d := d) S χ = 0 ∧
      localVacancies (d := d) S χ = 0 ∧
      ‖ψ - χ‖ ^ 2 ≤
        ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ) := by
  let full (X : Occupation d L) : Prop :=
    ∀ x ∈ S, x ∉ vacant (d := d) X ∧ x ∉ FixedU.doublons (d := d) X
  let χ : Vec d L := WithLp.toLp 2 (fun X => if full X then ψ X else 0)
  have hd : ∀ x ∈ S, doubleOp x χ = 0 := by
    intro x hx
    ext X
    change doubleOp x χ X = 0
    rw [double_apply (d := d)]
    split_ifs with h
    · have hm : x ∈ FixedU.doublons (d := d) X := by
        simpa [FixedU.doublons] using h
      have hf : ¬full X := fun hh => (hh x hx).2 hm
      simp [χ, hf]
    · rfl
  have he : ∀ x ∈ S, emptyOp x χ = 0 := by
    intro x hx
    ext X
    change emptyOp x χ X = 0
    rw [empty_apply (d := d)]
    split_ifs with h
    · have hm : x ∈ vacant (d := d) X := by
        simpa [vacant] using h
      have hf : ¬full X := fun hh => (hh x hx).1 hm
      simp [χ, hf]
    · rfl
  obtain ⟨hdS, heS⟩ := local_defects_eq_zero S χ hd he
  refine ⟨χ, hdS, heS, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [emptyOp_expect_eq, doubleOp_expect_eq, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_le_sum fun X _ => ?_
  have hh (x : V d L) (_ : x ∈ S) :
      0 ≤
        (if x ∈ vacant (d := d) X then ‖ψ X‖ ^ 2 else 0) +
        (if x ∈ FixedU.doublons (d := d) X then ‖ψ X‖ ^ 2 else 0) := by
    split_ifs <;> positivity
  by_cases hx : full X
  · simpa [χ, hx] using Finset.sum_nonneg hh
  · have hbad : ∃ x ∈ S,
        x ∈ vacant (d := d) X ∨ x ∈ FixedU.doublons (d := d) X := by
      by_contra h
      apply hx
      intro x hxs
      constructor
      · intro hv
        exact h ⟨x, hxs, Or.inl hv⟩
      · intro hd
        exact h ⟨x, hxs, Or.inr hd⟩
    obtain ⟨x, hxs, hbad⟩ := hbad
    have hsingle :
        ‖ψ X‖ ^ 2 ≤
          (if x ∈ vacant (d := d) X then ‖ψ X‖ ^ 2 else 0) +
          (if x ∈ FixedU.doublons (d := d) X then ‖ψ X‖ ^ 2 else 0) := by
      rcases hbad with hv | hd
      · rw [ite_eq_left hv]
        have hn :
            0 ≤ if x ∈ FixedU.doublons (d := d) X then ‖ψ X‖ ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith
      · rw [ite_eq_left hd]
        have hn :
            0 ≤ if x ∈ vacant (d := d) X then ‖ψ X‖ ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith
    simpa [χ, hx] using hsingle.trans (Finset.single_le_sum hh hxs)

theorem cost_defects (S : SetOfSites d L) (A : Op d L) (hA : A.IsSymmetric)
    (hz : ∀ χ : Vec d L, localDoublons (d := d) S χ = 0 →
      localVacancies (d := d) S χ = 0 → A χ = 0) (ψ : Vec d L) :
    |expect A ψ| ≤ onorm (d := d) A *
      ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ) := by
  obtain ⟨χ, hd, he, hdist⟩ := defect_free_restriction S ψ
  have hker : A χ = 0 := hz χ hd he
  have hcross : ⟪χ, A ψ⟫_ℂ = 0 := by
    rw [← hA χ ψ,hker,inner_zero_left]
  have hexpect : expect A ψ = expect A (ψ - χ) := by
    change (⟪ψ, A ψ⟫_ℂ).re = (⟪ψ - χ, A (ψ - χ)⟫_ℂ).re
    simp only [map_sub, hker, sub_zero, inner_sub_left, hcross]
  calc
    |expect A ψ| = |expect A (ψ - χ)| := congrArg abs hexpect
    _ ≤ onorm (d := d) A * ‖ψ - χ‖ ^ 2 :=
      FixedU.unit_cost A (ψ - χ)
    _ ≤ onorm (d := d) A *
        ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ) :=
      mul_le_mul_of_nonneg_left hdist (norm_nonneg _)

private lemma defect_expect_nonneg (x : V d L) (ψ : Vec d L) :
    0 ≤ expect (emptyOp x) ψ + expect (doubleOp x) ψ := by
  exact add_nonneg (emptyOp_expect_nonneg x ψ) (doubleOp_expect_nonneg x ψ)

private lemma full_short_sum {α : Type} [Fintype α] [DecidableEq α]
    (w : Finset α → ℝ) (P : α → ℝ) (B : ℝ)
    (hw : ∀ S, 0 ≤ w S) (hp : ∀ x, 0 ≤ P x)
    (hm : ∀ x, (∑ S : Finset α, if x ∈ S then w S else 0) ≤ B) :
    (∑ S : Finset α, w S * ∑ x ∈ S, P x) ≤ B * ∑ x, P x := by
  calc
    (∑ S : Finset α, w S * ∑ x ∈ S, P x) =
        ∑ S : Finset α,
          if Disjoint S (Finset.univ : Finset α) then 0
          else w S * ∑ x ∈ S, P x := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hd : Disjoint S (Finset.univ : Finset α)
      · have hs : S = ∅ := by
          exact Finset.eq_empty_of_forall_notMem fun x hx =>
            Finset.disjoint_left.mp hd hx (Finset.mem_univ x)
        simp [hs]
      · simp [hd]
    _ ≤ B * ∑ x, P x := by
      apply FixedU.short_sum
        (Finset.univ : Finset α) (Finset.univ : Finset α) w P B hw hp
      · intro S _ _
        exact Finset.subset_univ S
      · intro x _
        exact hm x

private lemma full_touch_sum {α : Type} [Fintype α] [DecidableEq α]
    (w : Finset α → ℝ) (B : ℝ)
    (hw : ∀ S, 0 ≤ w S) (he : w ∅ = 0)
    (hm : ∀ x, (∑ S : Finset α, if x ∈ S then w S else 0) ≤ B) :
    (∑ S : Finset α, w S) ≤ B * (Finset.univ : Finset α).card := by
  calc
    (∑ S : Finset α, w S) =
        ∑ S : Finset α,
          if Disjoint S (Finset.univ : Finset α) then 0 else w S := by
      apply Finset.sum_congr rfl
      intro S _
      by_cases hd : Disjoint S (Finset.univ : Finset α)
      · have hs : S = ∅ := by
          exact Finset.eq_empty_of_forall_notMem fun x hx =>
            Finset.disjoint_left.mp hd hx (Finset.mem_univ x)
        simp [hs, he]
      · simp [hd]
    _ ≤ B * (Finset.univ : Finset α).card := by
      apply FixedU.touch_sum (Finset.univ : Finset α) w B hw
      intro x _
      exact hm x

private lemma interaction_restrict_bound (hA : Z.BoundsAt U C₀ ε L)
    (ψ : Vec d L) (hn : ‖ψ‖ = 1) :
    (|expect (total (Z.term L)) ψ| ≤
      (∑ S : SetOfSites d L, onorm (d := d) (restrict Z.short L S) *
        ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ)) +
      ∑ S : SetOfSites d L, onorm (d := d) (restrict Z.tail L S)) ∧
    onorm (d := d) (restrict Z.tail L (∅ : SetOfSites d L)) = 0 := by
  have hadd (A B : Op d L) :
      expect (A + B) ψ = expect A ψ + expect B ψ := by
    change (⟪ψ, (A + B) ψ⟫_ℂ).re =
      (⟪ψ, A ψ⟫_ℂ).re + (⟪ψ, B ψ⟫_ℂ).re
    rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  have hexpand :
      expect (total (Z.term L)) ψ =
        (∑ S : SetOfSites d L, expect (restrict Z.short L S) ψ) +
        ∑ S : SetOfSites d L, expect (restrict Z.tail L S) ψ := by
    change expect (∑ S : SetOfSites d L,
      (restrict Z.short L S + restrict Z.tail L S)) ψ = _
    rw [Spin.expect_sum]
    simp_rw [hadd, Finset.sum_add_distrib]
  have hshort (S : SetOfSites d L) :
      |expect (restrict Z.short L S) ψ| ≤
        onorm (d := d) (restrict Z.short L S) *
          ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ) := by
    exact cost_defects S (restrict Z.short L S)
      (hA.1.2.1 S) ((hA.2.2.1 S).2.2.2) ψ
  have htail (S : SetOfSites d L) :
      |expect (restrict Z.tail L S) ψ| ≤
        onorm (d := d) (restrict Z.tail L S) := by
    change |(⟪ψ, (restrict Z.tail L S) ψ⟫_ℂ).re| ≤
      onorm (d := d) (restrict Z.tail L S)
    simpa only [hn, one_pow, mul_one] using
      (FixedU.unit_cost (restrict Z.tail L S) ψ)
  constructor
  · rw [hexpand]
    calc
      |(∑ S : SetOfSites d L, expect (restrict Z.short L S) ψ) +
          ∑ S : SetOfSites d L, expect (restrict Z.tail L S) ψ| ≤
          |∑ S : SetOfSites d L, expect (restrict Z.short L S) ψ| +
          |∑ S : SetOfSites d L, expect (restrict Z.tail L S) ψ| :=
        abs_add_le _ _
      _ ≤ (∑ S : SetOfSites d L, |expect (restrict Z.short L S) ψ|) +
          ∑ S : SetOfSites d L, |expect (restrict Z.tail L S) ψ| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ S : SetOfSites d L, onorm (d := d) (restrict Z.short L S) *
            ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ)) +
          ∑ S : SetOfSites d L, onorm (d := d) (restrict Z.tail L S) :=
        add_le_add (Finset.sum_le_sum fun S _ => hshort S)
          (Finset.sum_le_sum fun S _ => htail S)
  · rw [hA.2.1.1.zero]
    simp [onorm]

theorem interaction_cost (hu : 0 < U) (hc : 0 ≤ C₀) (hA : Z.BoundsAt U C₀ ε L)
    (ψ : Vec d L) (hn : ‖ψ‖ = 1) :
    |expect (total (Z.term L)) ψ| ≤
      shortFactor d C₀ * exchangeJ U * (expect (E d L) ψ + expect (D d L) ψ) +
      ε * exchangeJ U * torusSites d L := by
  have hj : 0 < exchangeJ U := by
    unfold exchangeJ
    positivity
  obtain ⟨hbound, htail_empty⟩ := interaction_restrict_bound hA ψ hn
  have hshort :
      (∑ S : SetOfSites d L, onorm (d := d) (restrict Z.short L S) *
        ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ)) ≤
      shortFactor d C₀ * exchangeJ U *
        ∑ x : V d L, (expect (emptyOp x) ψ + expect (doubleOp x) ψ) := by
    apply full_short_sum
      (fun S : SetOfSites d L => onorm (d := d) (restrict Z.short L S))
      (fun x : V d L => expect (emptyOp x) ψ + expect (doubleOp x) ψ)
      (shortFactor d C₀ * exchangeJ U)
    · intro S
      exact norm_nonneg _
    · intro x
      exact defect_expect_nonneg x ψ
    · intro x
      exact Remove.short_moment hA hj hc x
  have htail :
      (∑ S : SetOfSites d L, onorm (d := d) (restrict Z.tail L S)) ≤
        ε * exchangeJ U * torusSites d L := by
    have ht := full_touch_sum
      (fun S : SetOfSites d L => onorm (d := d) (restrict Z.tail L S))
      (ε * exchangeJ U)
      (fun _ => norm_nonneg _)
      htail_empty
      (fun x => Remove.long_moment hA x)
    simpa [V, Site, torusSites] using ht
  have hsum :
      (∑ x : V d L, (expect (emptyOp x) ψ + expect (doubleOp x) ψ)) =
        expect (E d L) ψ + expect (D d L) ψ := by
    simp only [E, D, Spin.expect_sum, Finset.sum_add_distrib]
  calc
    |expect (total (Z.term L)) ψ| ≤
        (∑ S : SetOfSites d L, onorm (d := d) (restrict Z.short L S) *
          ∑ x ∈ S, (expect (emptyOp x) ψ + expect (doubleOp x) ψ)) +
        ∑ S : SetOfSites d L, onorm (d := d) (restrict Z.tail L S) := hbound
    _ ≤ shortFactor d C₀ * exchangeJ U *
          (∑ x : V d L, (expect (emptyOp x) ψ + expect (doubleOp x) ψ)) +
        ε * exchangeJ U * torusSites d L := add_le_add hshort htail
    _ = shortFactor d C₀ * exchangeJ U *
          (expect (E d L) ψ + expect (D d L) ψ) +
        ε * exchangeJ U * torusSites d L := by rw [hsum]

end ExactHubbard.Leaf
