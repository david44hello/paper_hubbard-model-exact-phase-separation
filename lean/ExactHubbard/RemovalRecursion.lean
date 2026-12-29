-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RemovalFactor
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

variable {W : Type} [Fintype W] [DecidableEq W] {x : W} {S D : Finset W}
    (θ : W → ℝ) (ζ η : TJConf W) (M : Entries W)

def kernelTerm (θ : W → ℝ) (S D : Finset W) (M : Entries W) (ζ η : TJConf W) :=
  (cutCoeff θ S D ζ:ℂ) * cutCoeff θ S D η * M (unfillHoles D ζ) (unfillHoles D η)

def cutDensity (θ : W → ℝ) (S : Finset W) (M : Entries W) (ζ η : TJConf W) :=
  ∑ D ∈ S.powerset, kernelTerm θ S D M ζ η

lemma term_stay (hx : x ∉ S) (D : Finset W) :
    kernelTerm θ (insert x S) D M ζ η =
      (retainFactor x (θ x) ζ:ℂ) * retainFactor x (θ x) η * kernelTerm θ S D M ζ η := by
  simp only [kernelTerm,coeff_stay _ _ hx,Complex.ofReal_mul]
  ring

lemma term_hit (hx : x ∉ S) (hd : D ⊆ S) :
    kernelTerm θ (insert x S) (insert x D) M ζ η =
      if ζ x = some 0 ∧ η x = some 0 then
        (Real.sin (θ x):ℂ)^2 * (remSign (stdSign W) {x} ζ:ℂ) *
          remSign (stdSign W) {x} η *
            kernelTerm θ S D M (unfillHoles {x} ζ) (unfillHoles {x} η)
      else 0 := by
  rw [kernelTerm,coeff_hit θ ζ hx hd,coeff_hit θ η hx hd]
  by_cases hz : ζ x = some 0
  · by_cases he : η x = some 0
    · rw [ite_eq_left hz,ite_eq_left he,ite_eq_left ⟨hz,he⟩,kernelTerm,
        unfill_twice,unfill_twice]
      have hh : ((∏ z ∈ D, (stdSign W).sgn z x : ℝ):ℂ)^2 = 1 := by
        rw [sq,← Complex.ofReal_mul,prod_mul_self_eq_one _ _ (fun y => (stdSign W).sq_one y x),
          Complex.ofReal_one]
      simp only [Complex.ofReal_mul]
      ring_nf
      rw [hh]
      ring
    simp [he]
  simp [hz]

lemma cut_density_empty : cutDensity θ ∅ M ζ η = M ζ η := by
  have h (a : TJConf W) : unfillHoles ∅ a = a := by funext y; simp [unfillHoles]
  simp [cutDensity,kernelTerm,h,cutCoeff,ValidRemoval,remSign,keptWeight]

theorem cut_density_insert (hx : x ∉ S) :
    cutDensity θ (insert x S) M ζ η = evolve x (θ x) (cutDensity θ S M) ζ η := by
  rw [cutDensity,Finset.sum_powerset_insert hx,evolve]
  congr 1
  · rw [cutDensity,Finset.mul_sum]
    exact Finset.sum_congr rfl fun D _ => term_stay θ ζ η M hx D
  split
  · rename_i he
    rw [cutDensity,Finset.mul_sum]
    exact Finset.sum_congr rfl fun D hd => by
      rw [term_hit θ ζ η M hx (Finset.mem_powerset.mp hd),ite_eq_left he]
  rename_i hn
  exact Finset.sum_eq_zero fun D hd => by
    rw [term_hit θ ζ η M hx (Finset.mem_powerset.mp hd),ite_eq_right hn]

lemma evolve_congr {N : Entries W} (h : ∀ a b, (holes a).card = (holes b).card → M a b = N a b)
    (he : (holes ζ).card = (holes η).card) (x : W) (t : ℝ) :
    evolve x t M ζ η = evolve x t N ζ η := by
  rw [evolve,evolve,h ζ η he]
  split
  · rename_i hx
    rw [h (unfillHoles {x} ζ) _ (by
      rw [unfill_one,unfill_one,Finset.card_insert_of_notMem (by simp [hx.1]),
        Finset.card_insert_of_notMem (by simp [hx.2]),he])]
  rfl

end ExactHubbard.Coherent
