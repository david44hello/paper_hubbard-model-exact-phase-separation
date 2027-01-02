-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.IncidentBonds
public import ExactHubbard.IncidentTerms
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Restore
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join
variable {L n : ℕ} [NeZero L] {U C₀ ε a a₀ μ : ℝ} {Z : Interaction d}
    {r : Recorded d L n} {f : Ensemble d L} {A N : SetOfSites d L}

def regionEnergy (f : Ensemble d L) (Z : Interaction d) (U a₀ μ : ℝ)
    (κ : V d L → ℝ) (A : SetOfSites d L) :=
  (∑ x ∈ A, atom f U a₀ μ κ x) + incident f U A + meeting f Z U A

def projectedEnergy (r : Recorded d L n) (U a μ : ℝ) (A : SetOfSites d L) :=
  (∑ x ∈ A, atom (projectedEnsemble r) U a μ 0 x) + incident (projectedEnsemble r) U A

lemma atom_comparison (hu : 24 ≤ U) (hm : 0 ≤ μ) (h : f.RecordedBy r)
    (a a₀ : ℝ) (κ : V d L → ℝ) (x : V d L) (hk : κ x ≤ U/4) :
    atom (projectedEnsemble r) U a μ 0 x ≤ atom f U a₀ μ κ x +
      (a-a₀) / polaronR d U ^ d.toNat := by
  have hd : d.toReal ≤ 3 := by cases d <;> norm_num [Dim.toReal]
  have hc : 0 ≤ U-2*d.toReal-κ x := by linarith
  rw [atom,atom,projected_D,vacancy_eq h,sub_div]
  linarith only [mul_nonneg (sq_nonneg (polaronR d U)) (mul_nonneg hc (avg_double f x)),
    mul_nonneg hm (avg_double f x)]

lemma site_comparison (hu : 24 ≤ U) (hm : 0 ≤ μ) (h : f.RecordedBy r)
    (a a₀ : ℝ) (κ : V d L → ℝ) (hk : ∀ x, κ x ≤ U/4) (A : SetOfSites d L) :
    (∑ x ∈ A, atom (projectedEnsemble r) U a μ 0 x) ≤
      (∑ x ∈ A, atom f U a₀ μ κ x) + (a-a₀) * regionVol (d := d) U A := by
  have hh := Finset.sum_le_sum (s := A) fun x _ => atom_comparison hu hm h a a₀ κ x (hk x)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
  refine hh.trans_eq ?_
  unfold regionVol
  ring

theorem projected_comparison (hu : 24 ≤ U) (hc : 0 ≤ C₀) (hm : 0 ≤ μ) (hl : 3 ≤ L)
    (hA : Z.BoundsAt U C₀ ε L) (h : f.RecordedBy r) (hs : expandTwo (d := d) A ⊆ N)
    (a a₀ : ℝ) (κ : V d L → ℝ) (hk : ∀ x, κ x ≤ U/4) :
    projectedEnergy r U a μ A ≤ regionEnergy f Z U a₀ μ κ A +
      (a-a₀+ε) * regionVol (d := d) U A +
      272 * (d.toNat:ℝ) * polaronR d U^2 * f.avg (localDoublons N) +
      shortFactor d C₀ / polaronR d U^d.toNat * (∑ x ∈ N, count f x) := by
  have hb := incident_cost (by linarith : 4 ≤ U) hl h hs
  have ht := (abs_le.mp (meeting_bound (by linarith : 0 < U) hc hA hs f)).1
  have ha := site_comparison hu hm h a a₀ κ hk A
  unfold projectedEnergy regionEnergy
  linarith only [ha,hb,ht]

end ExactHubbard.Restore
