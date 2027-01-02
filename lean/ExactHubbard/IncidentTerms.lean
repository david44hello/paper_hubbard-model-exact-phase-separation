-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExteriorRecord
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

def meeting (f : Ensemble d L) (Z : Interaction d) (U : ℝ) (A : SetOfSites d L) :=
  ∑ S, if Disjoint S A then 0 else internal f Z U S

lemma meeting_bound (hu : 0 < U) (hc : 0 ≤ C₀) (hA : Z.BoundsAt U C₀ ε L)
    (hs : expandTwo (d := d) A ⊆ N) (f : Ensemble d L) :
    |meeting f Z U A| ≤
      shortFactor d C₀ / polaronR d U^d.toNat * (∑ x ∈ N, count f x) +
        ε * regionVol (d := d) U A := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hb := short_sum A N (shortNorm Z L) (count f) (shortFactor d C₀ * exchangeJ U)
    (fun _ => onorm_nonneg _) (count_nonneg f)
    (by
      intro S hd hn
      obtain ⟨x,hx,ha⟩ := Finset.not_disjoint_iff.mp hd
      have h : restrict Z.short L S ≠ 0 := fun hz => hn (by simp [shortNorm,hz,onorm])
      have hT := connected_small _ (le_of_not_gt fun hh => h ((hA.2.2.1 S).1 hh))
        ((hA.1.1 S).1 h) hx
      exact fun y hy => hs (Finset.mem_biUnion.mpr ⟨x,ha,hT hy⟩))
    (fun x _ => Remove.short_moment hA hj hc x)
  have ht := touch_sum A (tailNorm Z L) (ε * exchangeJ U)
    (fun _ => onorm_nonneg _) (fun x _ => Remove.long_moment hA x)
  have h := mul_le_mul_of_nonneg_left (add_le_add hb ht) (sq_nonneg (polaronR d U))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.trans_eq ?_))
  · rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    split
    · simp
    · exact internal_bound hA f S
  · rw [regionVol,← scaled_volume d hu (shortFactor d C₀),← scaled_volume d hu (A.card:ℝ)]
    ring

end ExactHubbard.Restore
