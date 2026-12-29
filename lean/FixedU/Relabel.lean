-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Swap
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open HubbardCoexistence

open HubbardCoexistence.Phys
open scoped InnerProductSpace ComplexConjugate

namespace Spin
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def pull (e : ι ≃ ι) (g : Finset ι → ℝ) (x : Fock ι) : Fock ι :=
  WithLp.toLp 2 fun S => (g S : ℂ) * x (S.map e.toEmbedding)

def Signs (e : ι ≃ ι) (g : Finset ι → ℝ) : Prop :=
  Swap.Gauge (comapSign e (stdSign ι)) g

omit [DecidableEq ι] in
lemma pull_apply (e : ι ≃ ι) (g : Finset ι → ℝ) (x : Fock ι) (S : Finset ι) :
    pull e g x S = (g S : ℂ) * x (S.map e.toEmbedding) := rfl

variable {e : ι ≃ ι} {g : Finset ι → ℝ}

lemma pull_inner (hg : Signs e g) (x y : Fock ι) :
    ⟪pull e g x, pull e g y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Eq.trans ?_ (Equiv.sum_comp e.finsetCongr (fun S => ⟪x S,y S⟫_ℂ))
  refine Finset.sum_congr rfl fun S _ => ?_
  change _ = ⟪x (S.map e.toEmbedding),y (S.map e.toEmbedding)⟫_ℂ
  have h : (g S : ℂ) * (g S : ℂ) = 1 := by rw [← Complex.ofReal_mul,hg.1,Complex.ofReal_one]
  simp only [pull_apply,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
  linear_combination (y (S.map e.toEmbedding) * conj (x (S.map e.toEmbedding))) * h

lemma pull_norm (hg : Signs e g) (x : Fock ι) : ‖pull e g x‖ = ‖x‖ := by
  have h := pull_inner hg x x
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have h' : ‖pull e g x‖^2 = ‖x‖^2 := by exact_mod_cast h
  nlinarith [norm_nonneg x,norm_nonneg (pull e g x)]

def Transports (e : ι ≃ ι) (g : Finset ι → ℝ)
    (A B : Module.End ℂ (Fock ι)) : Prop :=
  ∀ ψ, A (pull e g ψ) = pull e g (B ψ)

lemma transport_bilinear (hg : Signs e g) (a b : ι) :
    Transports e g (create a * annihilate b) (create (e a) * annihilate (e b)) := by
  intro ψ
  ext S
  have hm (i : ι) : e i ∈ S.map e.toEmbedding ↔ i ∈ S := by simp
  by_cases h : a = b
  · subst b
    rw [pull_apply e g ((create (e a) * annihilate (e a)) ψ),
      create_annihilate_self_apply,create_annihilate_self_apply,pull_apply]
    simp only [hm]
    split <;> simp
  rw [create_annihilate_apply h,pull_apply,pull_apply,create_annihilate_apply (e.injective.ne h),
    hopAmp_map,hopTo_map]
  simp only [hm]
  split
  · rename_i hs
    rw [hg.2 b a S hs.1 hs.2]
    have he : (g S : ℂ)*(g S : ℂ) = 1 := by rw [← Complex.ofReal_mul,hg.1,Complex.ofReal_one]
    push_cast
    linear_combination -(hopAmp (stdSign ι) b a S * g (hopTo b a S) *
      ψ (hopTo (e b) (e a) (S.map e.toEmbedding))) * he
  · simp

namespace Transports
variable {A B A' B' : Module.End ℂ (Fock ι)}

omit [DecidableEq ι] in
lemma add (ha : Transports e g A A') (hb : Transports e g B B') : Transports e g (A+B) (A'+B') := by
  intro ψ
  rw [LinearMap.add_apply,ha,hb,LinearMap.add_apply]
  ext S
  simp [pull,mul_add]

omit [DecidableEq ι] in
lemma sub (ha : Transports e g A A') (hb : Transports e g B B') : Transports e g (A-B) (A'-B') := by
  intro ψ
  rw [LinearMap.sub_apply,ha,hb,LinearMap.sub_apply]
  ext S
  simp [pull,mul_sub]

omit [DecidableEq ι] in
lemma mul (ha : Transports e g A A') (hb : Transports e g B B') : Transports e g (A*B) (A'*B') := by
  intro ψ
  rw [Module.End.mul_apply,hb,ha,Module.End.mul_apply]

omit [DecidableEq ι] in
lemma smul (ha : Transports e g A A') (c : ℂ) : Transports e g (c • A) (c • A') := by
  intro ψ
  rw [LinearMap.smul_apply,ha,LinearMap.smul_apply]
  ext S
  simp [pull]
  ring

omit [DecidableEq ι] in
lemma zero (e : ι ≃ ι) (g : Finset ι → ℝ) : Transports e g 0 0 := by
  intro ψ
  ext S
  simp [pull]

omit [DecidableEq ι] in
lemma one (e : ι ≃ ι) (g : Finset ι → ℝ) : Transports e g 1 1 := by
  intro ψ
  simp

omit [DecidableEq ι] in
lemma prod {α : Type} (l : List α) (f f' : α → Module.End ℂ (Fock ι))
    (h : ∀ i, Transports e g (f i) (f' i)) :
    Transports e g (l.map f).prod (l.map f').prod := by
  induction l with
  | nil => exact one _ _
  | cons a l ih => simp only [List.map_cons,List.prod_cons]; exact (h a).mul ih

omit [DecidableEq ι] in
lemma sum {α : Type} (l : List α) (f f' : α → Module.End ℂ (Fock ι))
    (h : ∀ i, Transports e g (f i) (f' i)) :
    Transports e g (l.map f).sum (l.map f').sum := by
  induction l with
  | nil => exact zero _ _
  | cons a l ih => simp only [List.map_cons,List.sum_cons]; exact (h a).add ih

omit [DecidableEq ι] in
lemma sumOn {α : Type} (F : Finset α) (f f' : α → Module.End ℂ (Fock ι))
    (h : ∀ i, Transports e g (f i) (f' i)) :
    Transports e g (∑ i ∈ F, f i) (∑ i ∈ F, f' i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero _ _
  | insert x F hx ih => rw [Finset.sum_insert hx,Finset.sum_insert hx]; exact (h x).add ih

theorem eval (hg : Signs e g) (ha : Transports e g A A') (ψ : Fock ι) :
    expect A (pull e g ψ) = expect A' ψ := by rw [expect,ha,pull_inner hg]; rfl

end Transports
end Spin

end FixedU
