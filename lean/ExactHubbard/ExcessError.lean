-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ExcessSplit
public import FixedU.Crude55Cut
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

namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexOrder
variable {L p l q n : ℕ} [NeZero L] [NeZero p]
    {R η τ C₂ w δ : ℝ} {K : Cells .d2 L R w} {W : Window}

open SquareTJ.Crude55
variable {z : Sites .d2 L}

lemma Tests.component (h : Tests L p l q W R δ) (hd : 0 ≤ δ)
    (hr : 1 ≤ R) (hs : 4*R ≤ (q:ℝ)) (hdiv : q ∣ L) (hz : z ∈ corners .d2 L q)
    (f : CWave .d2 L) :
    D_pos_physC p l q W R f z ≤ D_Q_physC p l q W R f z +
      δ * (2*cubeKineticC R q f z + 3*occupation .d2 (Absorb.fiveCube .d2 L q z) f) := by
  have hq4 : 4 ≤ q := by exact_mod_cast (show (4:ℝ) ≤ q by linarith)
  have hq : 0 < q := by omega
  have hr' : 0 < R := by linarith
  let Y := Absorb.fiveCube .d2 L q z
  have hn := Crude.occupation_nonneg .d2 Y f
  have hk := Crude.kinetic_nonneg .d2 Y f
  refine max_le ?_ (le_add_of_nonneg_right (mul_nonneg hd ?_))
  · have hb := h (chiHatQ q z) (chiHatQ_mem_Icc q z)
      (fun x y hxy => (chiHatQ_lipschitz hq z hxy).trans
        (div_le_div_of_nonneg_right (by norm_num) (by positivity))) f
    have hN := Crude.occupation_mono (thicken_supp_subset hq hdiv hz hs) f
    have hu : ((q:ℝ)/R)⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ((le_div_iff₀ hr').mpr (by linarith)))
    have hM := (mul_le_of_le_one_left (Crude.occupation_nonneg .d2 _ f) hu).trans hN
    have hK := mul_le_mul_of_nonneg_left (weighted_kinetic_le hq4 hdiv hz f) (sq_nonneg R)
    have hc : R^2 * (16/(q:ℝ)^2) ≤ 1 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 4*R) hs 2]
    have hO := weighted_occupation_le hq hdiv hz f
    rw [add_comm,← neg_le_iff_add_nonneg']
    apply le_trans _ hb
    rw [neg_mul]
    apply neg_le_neg
    refine mul_le_mul_of_nonneg_left ?_ hd
    unfold Outside.weightedKinetic cubeKineticC
    unfold Y at hn
    linarith only [hK,hM,hO,mul_le_of_le_one_left hn hc]
  unfold cubeKineticC
  exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) hk))
    (mul_nonneg (by norm_num) hn)

theorem Tests.family (h : Tests L p l q W R δ) (hd : 0 ≤ δ)
    (hr : 1 ≤ R) (hs : 4*R ≤ (q:ℝ)) (hdiv : q ∣ L) (hz : z ∈ corners .d2 L q)
    (f : Family (Fin n) L) :
    familyExcess p l q W R f z ≤ Planar.excess p l q W R (fun i x => f x i) z +
      δ * (2*familyFive R q f z + 3*occupation .d2 (Absorb.fiveCube .d2 L q z) f) := by
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    h.component hd hr hs hdiv hz (fun x => f x i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, occupation_register] at hsum
  rw [excess_split]
  exact hsum.trans (add_le_add (le_max_right _ _) le_rfl)

end PlanarCost

end ExactHubbard.Coherent
