-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SwapModel
public import FixedU.Moments
public import HubbardCoexistence.Phys.PinnedHubbard.Spin
public import HubbardCoexistence.Phys.Bridge.Projected
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace

namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L]

lemma proj_expect (A : Op d L) {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) :
    expect (compress (d := d) A) ψ = expect A ψ := by
  unfold expect compress
  rw [Module.End.mul_apply,projectionOp_eq_self hp,Module.End.mul_apply]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : NoDouble X
  · simp [projectionOp,h]
  · simp [hp X h]

lemma one_site (x : V d L) (ψ : Vec d L) : ‖singleOp x ψ‖ ≤ ‖ψ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [singleOp_apply,siteOcc,Fin.sum_univ_two]
  split_ifs <;> norm_num

lemma singlet_norm (x y : V d L) (ψ : Vec d L) : ‖singletOp x y ψ‖ ≤ 13 * ‖ψ‖ := by
  have hsing : ‖(singleOp x * singleOp y) ψ‖ ≤ ‖ψ‖ :=
    (one_site (d := d) _ _).trans (one_site (d := d) _ _)
  have hspin (a : Fin 3) : ‖(spinOp a x * spinOp a y) ψ‖ ≤ 4 * ‖ψ‖ := by
    rw [Module.End.mul_apply]
    linarith only [Pin.norm_spinOp_le a x (spinOp a y ψ),Pin.norm_spinOp_le a y ψ]
  rw [singletOp,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul]
  refine (add_le_add le_rfl (norm_sum_le _ _)).trans ?_
  have hs := Finset.sum_le_sum (s := Finset.univ) fun a _ => hspin a
  norm_num at hsing hs ⊢
  linarith [norm_nonneg ψ]

lemma singlet_cost (x y : V d L) (ψ : Vec d L) :
    |expect (singletOp x y) ψ| ≤ 13 * ‖ψ‖^2 := by
  have h := (Complex.abs_re_le_norm (⟪ψ,singletOp x y ψ⟫_ℂ)).trans (norm_inner_le_norm _ _)
  exact h.trans ((mul_le_mul_of_nonneg_left (singlet_norm x y ψ) (norm_nonneg _)).trans_eq (by ring))

lemma expect_sum {α : Type} (s : Finset α) (A : α → Op d L) (ψ : Vec d L) :
    expect (∑ i ∈ s, A i) ψ = ∑ i ∈ s, expect (A i) ψ := by
  simp only [expect,LinearMap.sum_apply,inner_sum,Complex.re_sum]

lemma half_kinetic {ψ : Vec d L} (hp : ψ ∈ sectorP d L 0) :
    expect (hoppingOp (torusGraph d.toNat L)) ψ = 0 := by
  unfold expect
  rw [PiLp.inner_apply]
  suffices h : ∀ X, ⟪ψ X,hoppingOp (torusGraph d.toNat L) ψ X⟫_ℂ = 0 by
    rw [Finset.sum_eq_zero (fun X _ => h X), Complex.zero_re]
  intro X
  by_cases h : ψ X = 0
  · simp [h]
  have hfull := Swap.filled_of_mem hp h
  rw [hoppingOp_apply]
  suffices eq : ∀ x y : V d L, (torusGraph d.toNat L).Adj x y →
      ∀ i : Fin 2, (create (x,i) * annihilate (y,i)) ψ X = 0 by
    have hterm (x y : V d L) :
        (if (torusGraph d.toNat L).Adj x y then
          ∑ i : Fin 2, (create (x,i) * annihilate (y,i)) ψ X else 0) = 0 := by
      split
      · exact Finset.sum_eq_zero fun i _ => eq x y (by assumption) i
      · rfl
    simp only [hterm,Finset.sum_const_zero,neg_zero,inner_zero_right]
  intro x y ha i
  have hxy := ha.ne
  rw [create_annihilate_apply (by intro he; exact hxy (congrArg Prod.fst he))]
  split
  · rename_i hh
    obtain ⟨k,hk⟩ := hfull y (Finset.mem_univ _)
    have hki : k ≠ i := by rintro rfl; exact hh.2 hk
    have hk' : (y,k) ∈ hopTo (y,i) (x,i) X :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [hxy.symm],hk⟩)
    have hi : (y,i) ∈ hopTo (y,i) (x,i) X := Finset.mem_insert_self _ _
    have hn : ¬NoDouble (hopTo (y,i) (x,i) X) := by
      intro hd
      apply hd y
      rcases (show k = 0 ∧ i = 1 ∨ k = 1 ∧ i = 0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact ⟨hk',hi⟩
      · exact ⟨hi,hk'⟩
    rw [hp.1 _ hn,mul_zero]
  · rfl

def bond (J : ℝ) (ψ : Vec d L) (x y : V d L) : ℝ :=
  if (torusGraph d.toNat L).Adj x y then -(J/2) * expect (singletOp x y) ψ else 0

def terms (Z : Perturbation d) (J : ℝ) (ψ : Vec d L) (S : SetOfSites d L) : ℝ :=
  expect (Z.term S) ψ +
    ∑ x : V d L, ∑ y : V d L, if ({x,y} : SetOfSites d L) = S then bond J ψ x y else 0

lemma sum_terms (Z : Perturbation d) (J : ℝ) {ψ : Vec d L} (hp : ψ ∈ sectorP d L 0) :
    ∑ S, terms Z J ψ S = expect (Z.ham J L) ψ := by
  have hbond : (∑ S : SetOfSites d L, ∑ x : V d L, ∑ y : V d L,
      if ({x,y} : SetOfSites d L) = S then bond J ψ x y else 0) =
      ∑ x : V d L, ∑ y : V d L, bond J ψ x y := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp
  let G := torusGraph d.toNat L
  have hk : expect (compress (d := d) (hoppingOp G)) ψ = 0 :=
    (proj_expect _ hp.1).trans (half_kinetic hp)
  have hz := expect_sum (d := d) Finset.univ Z.term ψ
  have hex : expect (tJOp G J) ψ = ∑ x : V d L, ∑ y : V d L, bond J ψ x y := by
    change expect (compress (d := d) (hoppingOp G) -
      ((J / 2 : ℝ) : ℂ) • ∑ x, ∑ y, if G.Adj x y then singletOp x y else 0) ψ = _
    rw [expect,LinearMap.sub_apply,LinearMap.smul_apply,inner_sub_right,inner_smul_right,
      Complex.sub_re,Complex.re_ofReal_mul]
    unfold expect at hk
    rw [hk,zero_sub]
    simp only [LinearMap.sum_apply,inner_sum,Complex.re_sum,Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    unfold bond G expect
    split <;> simp
  rw [show Z.ham J L = tJOp G J + Z.total L from rfl]
  have ha : expect (tJOp G J + Z.total L) ψ = expect (tJOp G J) ψ + expect (Z.total L) ψ := by
    simp [expect,inner_add_right]
  rw [ha,hex,Perturbation.total,hz,add_comm]
  unfold terms
  rw [Finset.sum_add_distrib,hbond]

end Spin

end FixedU
