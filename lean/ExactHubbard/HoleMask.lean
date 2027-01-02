-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ActiveWeight
public import ExactHubbard.Spin
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Leaf Coherent WeakExchange.JointState
variable {L n : ℕ} [NeZero L] {U : ℝ} {f : Ensemble d L} {P : Recorded d L n}
    {g : TJConf (V d L) → ℝ}

def holeMask (w : Region d L → ℝ) := maskOp (d := d) (w ∘ vacant (d := d))

lemma holeMask_apply (w : Region d L → ℝ) (ψ : Vec d L) (X : Occupation d L) :
    holeMask w ψ X = (w (vacant (d := d) X) : ℂ) * ψ X := rfl

lemma holeMask_mean (w : Region d L → ℝ) (ψ : Vec d L) :
    expect (holeMask w) ψ = ∑ X, w (vacant (d := d) X) * ‖ψ X‖^2 := by
  rw [expect,PiLp.inner_apply,Complex.re_sum]
  exact Finset.sum_congr rfl fun X _ => by
    rw [holeMask_apply,← smul_eq_mul,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.re_ofReal_mul]
    simp [← Complex.ofReal_pow]

lemma mask_outside {S : Region d L} {w : Region d L → ℝ}
    (hw : ∀ X Y : Region d L, (∀ x ∉ S, x ∈ X ↔ x ∈ Y) → w X = w Y) :
    OutsideCommute (d := d) Sᶜ (holeMask w) := by
  intro x hx i
  have h : x ∈ S := of_not_not (fun ha => hx (Finset.mem_compl.mpr ha))
  constructor <;> unfold Commute SemiconjBy <;> ext ψ X <;>
    rw [Module.End.mul_apply,Module.End.mul_apply,holeMask_apply]
  · have he := hw (vacant (d := d) X) (vacant (d := d) (insert (x,i) X))
      (fun y hy => by simp [vacant,show y ≠ x from fun e => hy (e.symm ▸ h)])
    rw [annihilate_apply,annihilate_apply,he,holeMask_apply]
    split <;> ring
  have he := hw (vacant (d := d) X) (vacant (d := d) (X.erase (x,i)))
    (fun y hy => by simp [vacant,show y ≠ x from fun e => hy (e.symm ▸ h)])
  rw [create_apply,create_apply,he,holeMask_apply]
  split <;> ring

lemma strip_preserves (T : Strip d L U) (f : Ensemble d L) (w : Region d L → ℝ)
    (hw : ∀ X Y : Region d L, (∀ x ∉ T.S, x ∈ X ↔ x ∈ Y) → w X = w Y) :
    (T.applyTo f).avg (holeMask w) = f.avg (holeMask w) :=
  run_outside _ _ _ (mask_outside hw) (fun _ hx h => Finset.mem_compl.mp h (Finset.mem_toList.mp hx))

lemma remove_preserves (w : Region d L → ℝ) (x : V d L) (ψ : Vec d L) :
    Remove.changeAt (d := d) x ψ (holeMask w) = 0 := by
  have hf : holeMask w (removeDown x ψ) = removeDown x (holeMask w ψ) := by
    ext X
    rw [holeMask_apply,removeDown_apply,removeDown_apply,holeMask_apply]
    split
    · rename_i h
      rw [vacant_insert_down h.1]
      ring
    rw [mul_zero]
  have hd : holeMask w (doubleOp x ψ) = doubleOp x (holeMask w ψ) := by
    ext X
    rw [holeMask_apply,double_apply (d := d),double_apply (d := d),holeMask_apply]
    split <;> simp
  have hh : ⟪removeDown x ψ,holeMask w (removeDown x ψ)⟫_ℂ = ⟪ψ,doubleOp x (holeMask w ψ)⟫_ℂ := by
    rw [hf,← LinearMap.adjoint_inner_right,← Module.End.mul_apply,adjoint_removeDown_mul_self]
  rw [Remove.change_expand,expect,expect,hh,hd,← doubleOp_isSymmetric x (doubleOp x ψ),Remove.double_twice]
  ring

lemma erase_preserves (w : Region d L → ℝ) (ψ : Vec d L) :
    ∑ D, expect (holeMask w) (Ensemble.eraseBranch (d := d) ψ D) = expect (holeMask w) ψ := by
  have h (A : Region d L) : Restore.mean (d := d) A ψ (holeMask w) = expect (holeMask w) ψ := by
    induction A using Finset.induction_on with
    | empty => exact mean_empty _ _
    | @insert x A hx ih => simp only [mean_insert hx,ih,remove_preserves,Finset.sum_const_zero,add_zero]
  simpa only [Restore.mean,whole,show (Finset.univ : SetOfSites d L).powerset = Finset.univ by ext; simp]
    using h Finset.univ

theorem register_preserves (hP : f.RecordedBy P) (hg : IsLocalGauge (torusGraph d.toNat L) g)
    (w : Region d L → ℝ) :
    (∑ i, ∑ η, w (holes η) * ‖(numbered P).waves g i η‖^2) = f.avg (holeMask w) := by
  have he (a) : (∑ i, ‖(numbered P).waves g i a‖^2) = ∑ i, ‖P.waves g i a‖^2 := by
    have hd : ‖projectedFamily (numbered P) g a‖^2 = ‖projectedFamily P g a‖^2 := by
      rw [← real_inner_self_eq_norm_sq,euclid_inner_real_eq_re,numbered_gram,
        ← euclid_inner_real_eq_re,real_inner_self_eq_norm_sq,byNumber_norm]
    simpa only [PiLp.norm_sq_eq_of_L2,projectedFamily,WithLp.ofLp_toLp] using hd
  have h (i) : ∑ η, w (holes η) * ‖P.waves g i η‖^2 = expect (holeMask w) (P.ψ i) := by
    rw [holeMask_mean]
    refine Fintype.sum_of_injective emb emb_injective _ _ (fun X hx => ?_) fun η => ?_
    · have hz := P.projected i X (fun he => hx (exists_emb_of_noDouble he))
      simp [hz]
    have hv : vacant (d := d) (emb η) = holes η := Sec5.emb_emptySites η
    simp only [Recorded.waves,LocalGauge.gauged,hv,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq (g η),hg.sq_one,one_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,he,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun i _ => h i),recorded_mean hP]
  exact Finset.sum_congr rfl fun _ _ => erase_preserves _ _

end ExactHubbard.Layout
