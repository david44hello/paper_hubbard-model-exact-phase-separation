-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WeightedRead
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

open Join Restore WeakExchange.Outside
variable {d : Dim} {L n : ℕ} [NeZero L] (r : Recorded d L n) (g : TJConf (V d L) → ℝ)

lemma number_norm_sq (η : TJConf (V d L)) :
    ‖projectedFamily (numbered r) g η‖^2 = ‖projectedFamily r g η‖^2 := by
  rw [← real_inner_self_eq_norm_sq,euclid_inner_real_eq_re,numbered_gram,
    ← euclid_inner_real_eq_re,real_inner_self_eq_norm_sq,byNumber_norm]

/-- The ordered hopping form is insensitive to coherences between
different total particle counts, including after spatial weighting. -/
lemma number_bond (s : SignRule (V d L)) (u : V d L → ℝ) (x y : V d L) :
    weightedOrdCost s u x y (projectedFamily (numbered r) g) =
      weightedOrdCost s u x y (projectedFamily r g) := by
  refine Finset.sum_congr rfl fun η _ => ?_
  by_cases hx : η x = none
  · by_cases hy : η y = none
    · simp [hx,hy,number_norm_sq]
    have he : (holes (swapAt x y η)).card = (holes η).card := by
      rw [holes_swapAt_hop hx hy,hopTo,Finset.card_insert_of_notMem,
        Finset.card_erase_add_one (Exclusion.mem_holes.mpr hx)]
      exact fun h => hy (Exclusion.mem_holes.mp (Finset.mem_of_mem_erase h))
    simp only [ite_eq_left hx,ite_eq_right hy,norm_sub_sq_real,real_inner_smul_right,
      real_inner_smul_left,norm_smul,mul_pow,number_norm_sq,euclid_inner_real_eq_re,
      numbered_gram,byNumber_inner,ite_eq_left he]
  simp [hx]

theorem number_weighted (R : ℝ) (u : V d L → ℝ) :
    (∑ i, weightedKinetic d R u ((numbered r).waves g i)) =
      ∑ i, weightedKinetic d R u (r.waves g i) := by
  refine (weight_kinetic (d := d) (projectedFamily (numbered r) g) R u).trans
    (Eq.trans ?_ (weight_kinetic (d := d) (projectedFamily r g) R u).symm)
  simp only [weightedKinetic,number_bond]

theorem number_kinetic (Y : Region d L) :
    (∑ i, kinetic d Y ((numbered r).waves g i)) =
      ∑ i, kinetic d Y (r.waves g i) := by
  refine (kinetic_register Y (projectedFamily (numbered r) g)).trans
    (Eq.trans ?_ (kinetic_register Y (projectedFamily r g)).symm)
  refine Finset.sum_congr rfl fun e _ => ?_
  simpa only [weightedOrdCost_one] using number_bond r g (stdSign _) (fun _ => 1) e.1 e.2

open SquareTJ SquareTJ.Statements2D in
theorem number_five (r : Recorded .d2 L n) (g : TJConf (V .d2 L) → ℝ)
    (R : ℝ) (q : ℕ) (z : Sites .d2 L) :
    (∑ i, cubeKineticC R q ((numbered r).waves g i) z) =
      ∑ i, cubeKineticC R q (r.waves g i) z := by
  simp only [cubeKineticC,← Finset.mul_sum,number_kinetic]

end ExactHubbard.Coherent
