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
namespace Swap
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P : Finset ι} {s : SignRule ι} {g : Finset ι → ℝ}

theorem inner_splice (P : Finset ι) (hg : Gauge s g) (u v w z : Fock ι) :
    (∑ Y, ⟪splice P g u v Y,splice P g w z Y⟫_ℂ) = ⟪u,w⟫_ℂ * ⟪v,z⟫_ℂ := by
  have hs (T : Finset ι) : (g T : ℂ) * (g T : ℂ) = 1 := by
    rw [← Complex.ofReal_mul,hg.1,Complex.ofReal_one]
  let f (p : Finset ι × Finset ι) := ⟪u p.1,w p.1⟫_ℂ * ⟪v p.2,z p.2⟫_ℂ
  have h (X Y : Finset ι) :
      ⟪splice P g u v Y X,splice P g w z Y X⟫_ℂ = f (rearrange P (X,Y)) := by
    change _ = ⟪u (patch P X Y),w (patch P X Y)⟫_ℂ * ⟪v (patch P Y X),z (patch P Y X)⟫_ℂ
    simp only [splice, WithLp.ofLp_toLp, RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    calc
      _ = ((g X : ℂ) * g X) * ((g (patch P X Y) : ℂ) * g (patch P X Y)) *
          ((g (patch P Y X) : ℂ) * g (patch P Y X)) *
          ((w (patch P X Y) * conj (u (patch P X Y))) *
            (z (patch P Y X) * conj (v (patch P Y X)))) := by ring
      _ = _ := by rw [hs,hs,hs]; ring
  simp only [PiLp.inner_apply,h]
  have he := (rearrange P).sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  rw [Finset.sum_comm]
  refine he.trans ?_
  simp only [f,← Finset.mul_sum,← Finset.sum_mul]

theorem mass (P : Finset ι) (hg : Gauge s g) {u v : Fock ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∑ Y, ‖splice P g u v Y‖^2 = 1 := by
  have h := congrArg Complex.re (inner_splice P hg u v u v)
  simpa [inner_self_eq_norm_sq_to_K,hu,hv,Complex.re_sum,← Complex.ofReal_pow] using h

namespace Natural
variable {A B : Module.End ℂ (Fock ι)}

lemma add (ha : Natural P g A) (hb : Natural P g B) : Natural P g (A+B) := by
  intro ψ φ Y
  rw [LinearMap.add_apply,ha,hb,LinearMap.add_apply]
  ext X
  simp [splice]
  ring

lemma sub (ha : Natural P g A) (hb : Natural P g B) : Natural P g (A-B) := by
  intro ψ φ Y
  rw [LinearMap.sub_apply,ha,hb,LinearMap.sub_apply]
  ext X
  simp [splice]
  ring

lemma mul (ha : Natural P g A) (hb : Natural P g B) : Natural P g (A*B) := by
  intro ψ φ Y
  rw [Module.End.mul_apply,hb,ha,Module.End.mul_apply]

lemma smul (ha : Natural P g A) (c : ℂ) : Natural P g (c • A) := by
  intro ψ φ Y
  rw [LinearMap.smul_apply,ha,LinearMap.smul_apply]
  ext X
  simp [splice]
  ring

lemma zero (P : Finset ι) (g : Finset ι → ℝ) : Natural P g 0 := by
  intro ψ φ Y
  ext X
  simp [splice]

lemma one (P : Finset ι) (g : Finset ι → ℝ) : Natural P g 1 := by
  intro ψ φ Y
  simp

lemma prod (l : List (Module.End ℂ (Fock ι))) (h : ∀ T ∈ l, Natural P g T) :
    Natural P g l.prod := by
  induction l with
  | nil => exact one _ _
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

lemma sum (l : List (Module.End ℂ (Fock ι))) (h : ∀ T ∈ l, Natural P g T) :
    Natural P g l.sum := by
  induction l with
  | nil => exact zero _ _
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

lemma sumOn {α : Type} (F : Finset α) (a : α → Module.End ℂ (Fock ι))
    (h : ∀ i ∈ F, Natural P g (a i)) : Natural P g (∑ i ∈ F, a i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | insert x F hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem eval (hg : Gauge s g) (ha : Natural P g A) (ψ φ : Fock ι) (hφ : ‖φ‖ = 1) :
    ∑ Y, expect A (splice P g ψ φ Y) = expect A ψ := by
  have hi := inner_splice P hg ψ φ (A ψ) φ
  rw [inner_self_eq_norm_sq_to_K,hφ] at hi
  simp only [expect,ha ψ φ,← Complex.re_sum,hi]
  simp

end Natural
end Swap

end FixedU
