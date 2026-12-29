-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.InteriorTrace
public import ExactHubbard.ExteriorRecord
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

variable {d : Dim} {L : ℕ} [NeZero L] {α ι : Type} [Fintype α] [Fintype ι]
  {A : SetOfSites d L} {g : Occupation d L → ℝ} {T : Op d L}
open Join

/-- Isometric encoding of exterior amplitudes into a hole wave with
the remaining spin, measurement and ancillary labels in ι. -/
structure Analysis (d : Dim) (L : ℕ) [NeZero L] (α ι : Type) [Fintype α] [Fintype ι] where
  map : Vec d L → ι → Fock α
  iso : ∀ x y, (∑ t, ⟪map x t,map y t⟫_ℂ) = ⟪x,y⟫_ℂ

def separate (A : SetOfSites d L) (g : Occupation d L → ℝ)
    (ψ : Vec d L) (X : Occupation d L) : Vec d L :=
  WithLp.toLp 2 fun Y => Swap.splice (Swap.sites A) g ψ (fockVac _) Y X

lemma split_trace (hg : Order A g) (ψ : Vec d L) (ht : LocalOn A T) :
    eval (d := d) T (fun X Y => ⟪separate A g ψ X,separate A g ψ Y⟫_ℂ) =
      ⟪ψ,T ψ⟫_ℂ := by
  have he : Swap.Natural (Swap.sites (d := d) A) g T :=
    natural_local (Swap.inside _) hg (fun x hx i => (Swap.sites_mem A x i).mpr hx) ht
  have h := Swap.inner_splice (Swap.sites A) hg ψ (fockVac _) (T ψ) (fockVac _)
  simp only [← he ψ (fockVac _),inner_self_eq_norm_sq_to_K,norm_fockVac,
    RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_one,one_pow,mul_one] at h
  simp_rw [eval_vector (d := d) T,eval_sum] at h
  rw [eval_vector (d := d) T ψ]
  simp only [separate,PiLp.inner_apply]
  exact h

lemma eval_id (u : ι → Occupation d L → Fock α) :
    (eval (d := d) 1 (gram u)).re = mass u := by
  have he (X : Occupation d L) :
      (∑ Y, (1 : Op d L) (EuclideanSpace.single Y 1) X * gram u X Y) = gram u X X := by
    rw [Finset.sum_eq_single X]
    · simp
    · intro Y _ hy; simp [Ne.symm hy]
    simp
  rw [eval]
  simp_rw [he,gram_diag]
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re,mass]
  exact Finset.sum_comm

namespace Analysis
variable (M : Analysis d L α ι) (f : Ensemble d L)

def family (A : SetOfSites d L) (g : Occupation d L → ℝ)
    (i : Fin f.n × ι) (X : Occupation d L) :=
  M.map (separate A g (f.v i.1) X) i.2

lemma family_trace (hg : Order A g) (ht : LocalOn A T) :
    (eval (d := d) T (gram (M.family f A g))).re = f.avg T := by
  have he (X Y : Occupation d L) : gram (M.family f A g) X Y =
      ∑ i, ⟪separate A g (f.v i) X,separate A g (f.v i) Y⟫_ℂ := by
    rw [gram,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      M.iso (separate A g (f.v i) X) (separate A g (f.v i) Y)
  have he' : gram (M.family f A g) = fun X Y =>
      ∑ i, ⟪separate A g (f.v i) X,separate A g (f.v i) Y⟫_ℂ := funext fun X => funext (he X)
  rw [he',← eval_sum T (fun i X Y =>
    ⟪separate A g (f.v i) X,separate A g (f.v i) Y⟫_ℂ)]
  simp_rw [fun i => split_trace hg (f.v i) ht,Complex.re_sum]
  rfl

theorem represents (hg : Order A g) : Presents A f (M.family f A g) := by
  refine ⟨?_,fun _ ht => M.family_trace f hg ht⟩
  rw [← eval_id (d := d),M.family_trace f hg (T := 1) .one]
  simp only [Ensemble.avg,expect_one (d := d),f.unit]

end Analysis

end ExactHubbard.Coherent
