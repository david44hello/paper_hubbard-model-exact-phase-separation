-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.IntegratedSurface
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

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

/-- Equality of the two density matrices as tested by all linear functionals. -/
def SameForm (u : ι → E) (v : κ → E) :=
  ∀ f g : E →ₗ[ℂ] ℂ, ∑ i, ⟪f (u i),g (u i)⟫_ℂ = ∑ j, ⟪f (v j),g (v j)⟫_ℂ

lemma SameForm.map {u : ι → E} {v : κ → E} (h : SameForm u v) (T : E →ₗ[ℂ] F) :
    SameForm (fun i => T (u i)) (fun j => T (v j)) :=
  fun f g => h (f.comp T) (g.comp T)

lemma SameForm.bilinear {u : ι → E} {v : κ → E} {a : ι' → F} {b : κ' → F}
    (h : SameForm u v) (h' : SameForm a b) (f g : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) :
    (∑ i, ∑ j, ⟪f (u i) (a j),g (u i) (a j)⟫_ℂ) =
    (∑ i, ∑ j, ⟪f (v i) (b j),g (v i) (b j)⟫_ℂ) := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => h' (f (u i)) (g (u i)))) ?_
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset κ))]
  exact Finset.sum_congr rfl fun j _ => h (f.flip (b j)) (g.flip (b j))

variable {X : Type} [Fintype X]

lemma linear_entries (f : (X → ℂ) →ₗ[ℂ] ℂ) (ψ : X → ℂ) :
    f ψ = ∑ x, ψ x * f (Pi.single x 1) := by
  have he : ψ = ∑ x, ψ x • (Pi.single x (1:ℂ) : X → ℂ) := by
    ext y
    rw [Finset.sum_apply,Finset.sum_eq_single y]
    · simp
    · intro x _ hn
      simp [Pi.single_eq_of_ne hn.symm]
    simp
  calc
    f ψ = f (∑ x, ψ x • (Pi.single x (1:ℂ) : X → ℂ)) := congrArg f he
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]

lemma linear_gram (f g : (X → ℂ) →ₗ[ℂ] ℂ) (u : ι → X → ℂ) :
    (∑ i, ⟪f (u i),g (u i)⟫_ℂ) =
      ∑ x, ∑ y, (∑ i, ⟪u i x,u i y⟫_ℂ) * ⟪f (Pi.single x 1),g (Pi.single y 1)⟫_ℂ := by
  simp only [fun i => linear_entries f (u i),fun i => linear_entries g (u i),
    sum_inner,inner_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by
    simp only [RCLike.inner_apply,map_mul]; ring

lemma form_of_entries {u : ι → X → ℂ} {v : κ → X → ℂ}
    (h : ∀ x y, ∑ i, ⟪u i x,u i y⟫_ℂ = ∑ j, ⟪v j x,v j y⟫_ℂ) :
    SameForm u v := by
  intro f g
  rw [linear_gram,linear_gram]
  simp_rw [h]

omit [Fintype X] in
lemma SameForm.entry {u : ι → X → ℂ} {v : κ → X → ℂ}
    (h : SameForm u v) (x y : X) :
    ∑ i, ⟪u i x,u i y⟫_ℂ = ∑ j, ⟪v j x,v j y⟫_ℂ :=
  h (LinearMap.proj x) (LinearMap.proj y)

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}

theorem increment_congr {F : TJConf (V d L) → EuclideanSpace ℂ ι}
    {G : TJConf (V d L) → EuclideanSpace ℂ κ}
    (h : ∀ x y, ⟪F x,F y⟫_ℂ = ⟪G x,G y⟫_ℂ) (R m : ℝ) :
    increment d A B R m F = increment d A B R m G := by
  have hh (I : Region d L) : SameReducedState I F G := by
    funext x y
    simp only [reducedDensity,euclid_inner_real_eq_re,h]
  unfold increment
  simp_rw [fun I => (hh I).surfaceEnergy_eq R m (Finset.Subset.refl I)]

end ExactHubbard.Coherent
