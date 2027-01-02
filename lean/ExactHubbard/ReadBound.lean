-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReadCost
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c C : ℝ} {i : ℕ} {a : V d L} {Z : Interaction d}

lemma expected_charge (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hc : 0 < c) (hC : 0 < C)
    (hp : G.nodeBound Z U b c C) (hf : G.FineBound Z U b c)
    (hi : i ≤ G.k) (ha : a ∈ G.centers i) (X : Occupation d L) :
    G.expectedPrice Z U b c i a X ≤ ∑ m ∈ labels i,
      G.readWeight U b c i m (G.u U X i a)^2 * G.debit U b c (2*C+2) i a m X := by
  let v := G.u U X i a
  let n := G.readWeight U b c i .neither v
  let f := Real.sin (G.angle U b c i false v)
  let e := Real.sin (G.angle U b c i true v)
  let p := G.perBlock U b c i a X
  let w := G.noise U b c i
  have hpos : 0 < p := G.per_pos hu hb.1 hc i a X
  have h₀ : price Z U (G.testAngle U b c i a false) X ≤ C*p*(n^2+w^2) :=
    (G.coarse_charge hu hb.1 hc hp hi ha false X).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (G.first_activity hb U c i v) _) (mul_pos hC hpos).le)
  have h₁ : price Z U (G.testAngle U b c i a true) X ≤ C*p*(e^2+w^2) := by
    simpa only [strength,activity,or_true,true_or,ite_true] using
      G.coarse_charge hu hb.1 hc hp hi ha true X
  have h₂ : f^2 * price Z U (G.testAngle U b c i a true) X ≤ C*p*(n^2+w^2) := by
    have hn : n = f*e := rfl
    have hs : f^2*w^2 ≤ w^2 := mul_le_of_le_one_left (sq_nonneg _) (sin_square _)
    rw [hn,mul_pow]
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg f),
      mul_le_mul_of_nonneg_left hs (mul_pos hC hpos).le]
  have h₃ := G.fine_charge hu hb.1 hc hf ha X
  rw [expectedPrice,G.debit_mean]
  dsimp only [n,w,p,v,f] at h₀ h₂
  unfold testAngle at *
  linarith only [h₀,h₂,h₃,mul_nonneg hpos.le (sq_nonneg w)]

theorem from_prices (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hc : 0 < c) (hC : 0 < C)
    (hp : G.nodeBound Z U b c C) (hf : G.FineBound Z U b c) (hg : GoodTerms (Z.term L))
    (a₀ μ : ℝ) : G.ReadBound Z U a₀ μ b c (G.debit U b c (2*C+2)) := by
  intro i hi a ha ψ
  rw [Finset.sum_sub_distrib,sub_le_iff_le_add]
  refine (G.decision_energy Z hg U a₀ μ b c i a ψ).trans (add_le_add_right ?_ _)
  rw [Finset.sum_comm (s := labels i)]
  refine Finset.sum_le_sum fun X _ => ?_
  apply (mul_le_mul_of_nonneg_left (G.expected_charge hu hb hc hC hp hf hi ha X)
    (sq_nonneg ‖ψ X‖)).trans_eq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [outcome,norm_weight,mul_assoc]

end ExactHubbard.Layout
