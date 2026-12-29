-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SpatialMean
public import ExactHubbard.CutShare
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {L : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

namespace MeanOf
variable {f F : Ensemble d L} (h : MeanOf f F)
include h

lemma avg_atom (U a₀ μ : ℝ) (x : V d L) :
    atom F U a₀ μ 0 x = (∑ z, atom f U a₀ μ 0 z) / torusSites d L := by
  have hn := torusSites_pos_real d (L := L)
  simp only [atom,h.empty,h.double,Pi.zero_apply,localVacancies,D,avg_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,sites_card,
    nsmul_eq_mul,← Finset.mul_sum]
  field_simp

lemma avg_bond (U : ℝ) (x : V d L) :
    ∑ y, link F U x y = (∑ z, ∑ y, link f U z y) / torusSites d L := by
  simp_rw [h.bond U x]
  rw [← Finset.sum_div,Finset.sum_comm]
  have hh (t : V d L) :
      ∑ y, link f U (t+x) (t+y) = ∑ y, link f U (t+x) y :=
    Equiv.sum_comp (Equiv.addLeft t) (link f U (t+x))
  simp_rw [hh]
  exact congrArg (fun r : ℝ => r / torusSites d L)
    (Equiv.sum_comp (Equiv.addRight x) (fun z => ∑ y, link f U z y))

lemma avg_share (Z : Interaction d) (U : ℝ) (x : V d L) :
    share (internal F Z U) x = (∑ z, share (internal f Z U) z) / torusSites d L := by
  let a (t : V d L) (S : SetOfSites d L) := internal f Z U (shiftS (d := d) t S)
  have he (t : V d L) : share (a t) x = share (internal f Z U) (t+x) :=
    share_map (Equiv.addLeft t) (fun _ => rfl) x
  have hh : ∑ t, share (a t) x = ∑ z, share (internal f Z U) z := by
    simp_rw [he]
    exact Equiv.sum_comp (Equiv.addRight x) (share (internal f Z U))
  rw [← hh,share]
  simp only [share]
  rw [Finset.sum_comm (s := (Finset.univ : SetOfSites d L)),Finset.sum_div]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hx : x ∈ S
  · simp only [hx,ite_true,h.term,a,← Finset.sum_div]
    rw [div_right_comm]
  simp [hx]

theorem uniform (hA : Z.BoundsAt U C₀ ε L) (a₀ μ : ℝ) (x : V d L) :
    shareAt F Z U a₀ μ 0 x = f.energy Z U a₀ μ Finset.univ 0 / torusSites d L := by
  rw [← share_sum hA f]
  unfold shareAt
  rw [h.avg_atom,h.avg_bond,h.avg_share,Finset.sum_add_distrib,Finset.sum_add_distrib,
    add_div,add_div]

end MeanOf

end ExactHubbard.Join
