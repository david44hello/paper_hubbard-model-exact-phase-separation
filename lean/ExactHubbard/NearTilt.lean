-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReadCollar
public import ExactHubbard.UniformLeaf
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U b c₅ ε : ℝ}

def raise (U : ℝ) (A : SetOfSites d L) (κ : V d L → ℝ) (x : V d L) :=
  κ x + if x ∈ A then U/8 else 0

omit [NeZero L] in
lemma raise_mem (hu : 8 ≤ U) (A : SetOfSites d L) {κ : V d L → ℝ}
    (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) 1) (x : V d L) :
    raise (d := d) U A κ x ∈ Set.Icc (0:ℝ) (U/4) := by
  unfold raise
  split <;> constructor <;> linarith only [hu,(hk x).1,(hk x).2]

def nearDoublons (U : ℝ) (A : SetOfSites d L) (ψ : Vec d L) :=
  polaronR d U ^ 2 * U * expect (localDoublons (d := d) A) ψ

lemma split_near (Z : Interaction d) (U a₀ m : ℝ) (A : SetOfSites d L)
    (κ : V d L → ℝ) (ψ : Vec d L) :
    grand Z U a₀ m Finset.univ κ ψ =
      grand Z U a₀ m Finset.univ (raise (d := d) U A κ) ψ +
        nearDoublons (d := d) U A ψ / 8 := by
  simp only [grand,raise,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    ← Finset.mul_sum,nearDoublons,localDoublons,Spin.expect_sum]
  ring

lemma raise_cost (hu : 0 < U) (A : SetOfSites d L) (κ : V d L → ℝ) (ε : ℝ) :
    cost (d := d) U ε (raise (d := d) U A κ) Finset.univ =
      cost (d := d) U ε κ Finset.univ +
        ε^2 * exchangeJ U ^ 2 / 2 * regionVol (d := d) U A := by
  simp only [cost,raise,Finset.sum_add_distrib]
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul,regionVol,← Join.scaled_volume d hu]
  have hh : exchangeJ U * U = 4 := div_mul_cancel₀ _ hu.ne'
  linear_combination (polaronR d U ^ 2 * ε^2 * exchangeJ U ^ 3 * A.card / 8) * hh

end ExactHubbard.Layout
