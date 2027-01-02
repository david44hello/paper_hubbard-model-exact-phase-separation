-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TorusTranslation
public import FixedU.FlexReduction
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open Join Restore Leaf WeakExchange.Outside
variable {d : Dim} {L n : ℕ} [NeZero L] {I B : Region d L} {R m U : ℝ}
    {F : CWave d L} {g : TJConf (V d L) → ℝ}

lemma empty_internal (h : ∀ x ∈ B, Exclusion.siteWt F x = 0) :
    kinetic d B F = 0 ∧ occupation d B F = 0 := by
  have hz (x) (hx : x ∈ B) (η) (he : η x = none) : F η = 0 := by
    have hp : ‖F η‖^2 ≤ Exclusion.siteWt F x := by
      rw [Exclusion.siteWt]
      have h₁ := Finset.single_le_sum
        (f := fun ζ : TJConf (V d L) => if ζ x = none then ‖F ζ‖^2 else 0)
        (fun ζ _ => by split <;> positivity) (Finset.mem_univ η)
      rwa [ite_eq_left he] at h₁
    rw [h x hx] at hp
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F η)])
  constructor
  · refine Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun η _ => ?_
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
    by_cases ha : η e.1 = none
    · simp [ha,hz _ hx _ ha,hz _ hy (swapAt e.1 e.2 η) (by rw [swapAt_right,ha])]
    simp [ha]
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : F η = 0
  · simp [hη]
  have he : holes η ∩ B = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
    hη (hz x (Finset.mem_inter.mp hx).2 η (by simpa [holes] using (Finset.mem_inter.mp hx).1))
  simp [he]

lemma disjoint_singlets (h : Gap (d := d) I B) (F : CWave d L) :
    singlets d (I ∪ B) F = singlets d I F + singlets d B F := by
  have hd : Disjoint (bonds d L I) (bonds d L B) := by
    refine Finset.disjoint_left.mpr fun e hi hj => Finset.disjoint_left.mp h.disjoint
      (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hj).1).1
  have he : bonds d L (I ∪ B) = bonds d L I ∪ bonds d L B := by
    ext ⟨x,y⟩
    simp only [bonds,Finset.mem_union,Finset.mem_product,Finset.mem_filter]
    by_cases ha : (torusGraph d.toNat L).Adj x y
    · have h₁ : x ∈ I → y ∉ B := fun hx hy => h.space x hx y hy ha
      have h₂ : y ∈ I → x ∉ B := fun hy hx => h.space y hy x hx ha.symm
      tauto
    tauto
  rw [singlets,he,Finset.sum_union hd,add_div]; rfl

lemma split_volume (h : Gap (d := d) I B) :
    ((Finset.univ : Region d L).card:ℝ) =
      I.card + (B.card:ℝ) + ((Iᶜ ∩ Bᶜ).card:ℝ) := by
  have he := Finset.card_add_card_compl (I ∪ B)
  rw [Finset.card_union_of_disjoint h.disjoint,Finset.compl_union] at he
  rw [Finset.card_univ]; exact_mod_cast he.symm

theorem masked_exterior (h : Gap (d := d) I B) (hR : 0 < R)
    (h0 : ∀ x ∈ B, Exclusion.siteWt F x = 0) (m : ℝ) :
    Flex.activeExterior d R m Iᶜ Bᶜ F ≤
      localGrand d R m Finset.univ F - localGrand d R m I F - localGrand d R m B F +
        (boundary d L (I ∪ B)).card / R^d.toNat * nsq F := by
  obtain ⟨hk,ho⟩ := empty_internal (d := d) h0
  have hs := singlets_cut d (I ∪ B) F
  rw [disjoint_singlets h,Finset.compl_union] at hs
  have hd := div_le_div_of_nonneg_right hs (pow_nonneg hR.le d.toNat)
  have hh := congrArg (R^2 * ·) (kinetic_add_kineticTouching_compl I F)
  rw [mul_add] at hh
  unfold Flex.activeExterior localGrand
  rw [split_volume h,hk,ho,← occupation_cut d I]
  simp only [div_eq_mul_inv] at hd ⊢
  linarith only [hd,hh]

end ExactHubbard.Coherent
