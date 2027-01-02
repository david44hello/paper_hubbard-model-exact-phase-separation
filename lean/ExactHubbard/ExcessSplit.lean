-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarKernel
public import ExactHubbard.PlanarTests
public import ExactHubbard.PlanarResolution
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

variable {d : Dim} {L : ℕ} [NeZero L] {ι : Type} [Fintype ι]
lemma Weighted.scaled {p : WeakExchange.Pair d L} {P : ι → WeakExchange.Pair d L}
    {t : ℝ} {w : ι → ℝ} (h : Weighted p P t w)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    Weighted (Absorb.scalePair p u hu) (fun i => Absorb.scalePair (P i) u hu) t w := by
  refine ⟨h.total,h.region,
    h.spin,?_⟩
  ext a b
  have hh := congrArg (fun A : Kernel d L => A a b) h.kernel
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hh
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Absorb.scalePair_Γ]
  rw [show (t:ℂ) * (u a.1 * p.Γ a b * u b.1) =
    u a.1 * ((t:ℂ) * p.Γ a b) * u b.1 by ring,hh,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring


namespace PlanarCost
open MeasureTheory WeakExchange.CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open HubbardDoping.Body HubbardDoping.Spin
open scoped ComplexOrder
variable {L p l q n : ℕ} [NeZero L] [NeZero p]
    {R η τ C₂ w δ : ℝ} {K : Cells .d2 L R w} {W : Window}


set_option maxHeartbeats 1100000 in
/-- The discrepancy of the mixed state is the sum of the signed
component discrepancies before the positive part is taken. -/
lemma excess_split (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (f : Family (Fin n) L) (z : V .d2 L) :
    Planar.excess p l q W R (fun i x => f x i) z =
      max 0 (∑ i, D_Q_physC p l q W R (fun x => f x i) z) := by
  unfold Planar.excess D_Q_physC D_chiC
  rw [Finset.sum_sub_distrib]
  congr 2
  let u := chiHatQ (L := L) q z
  have hu := chiHatQ_mem_Icc (L := L) q z
  simp only [Planar.labelMean,partSingleMean2DC]
  rw [← Law.mean_sum]
  refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
  refine Eq.trans ?_ (integral_finsetSum Finset.univ (fun i _ =>
    (integrable_part_scalePair_rawPair_all P (fun x => f x i) u hu W R 0 Finset.univ).2.2.1))
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    ((raw_weighted P f ω).scaled u hu).qbar W R Finset.univ)

end PlanarCost

end ExactHubbard.Coherent
