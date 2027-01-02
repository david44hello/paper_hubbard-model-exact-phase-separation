-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarSingle
public import ExactHubbard.PlanarConditions
public import ExactHubbard.LocalLoss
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
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]
open WeakExchange.ReadingMatch FixedU.Marginal
variable {p l q n : ℕ} [NeZero p] {R μ τ δ w η : ℝ}
    {W : Window} {K : Cells .d2 L R w} {F : Family (Fin n) L}
    {Z : Region .d2 L}

lemma one_loss (D : WeakExchange.Grid .d2 L q) (K : Cells .d2 L R w)
    (hp : CellParams L p l) (hl : 2*l ≤ q) (hL : 100*l+6 < L)
    (hτ : 0 < τ) (hR : 0 < R) (hs : 21*w*R + ((104*l:ℕ):ℝ) ≤ q)
    {a : Sites .d2 L} (ha : a ∈ corners .d2 L q) (F : Family (Fin n) L) :
    familyMean p l F (lostAt p l F τ (lossRegion .d2 L q R w a)) ≤
      lossRate l R τ * Heat.fiveEnergy .d2 R q F a := by
  let Y := lossRegion .d2 L q R w a
  have he : familyMean p l F (lostAt p l F τ Y) =
      ∑ i, partSingleMean2DC p l (fun x => F x i) (fun P ω =>
        (partRawPair P (fun x => F x i) ω).localTrace (Y \ partNoReadRegion τ P Finset.univ ω)) := by
    unfold familyMean partSingleMean2DC lostAt
    rw [← Law.mean_sum]
    refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
    simp_rw [fun ω => (raw_weighted P F ω).trace (Y \ partNoReadRegion τ P Finset.univ ω)]
    exact integral_finsetSum _ fun i _ =>
      (integrable_part_cube_branch D K hR τ 1 Finset.univ (fun x => F x i) a P).2.1
  have hbound (i : Fin n) := partSingleMean2D_traceLoss_le D (M := 0)
    (allowed_unread D 1 1 (fun x => F x i)) hp hl hL hτ hR hs ha
  simp only [nonVoidZone_unread D.positive] at hbound
  rw [he]
  refine (Finset.sum_le_sum fun i _ => hbound i).trans_eq ?_
  rw [← Finset.mul_sum]
  exact congrArg (lossRate l R τ * ·) (familyFive_eq R q F a)

lemma loss_eq (e : SpinRow .d2 L) {Y Z : Region .d2 L} (hy : Y ⊆ Z) :
    e.loss Z Y = e.loss Finset.univ Y := by
  unfold SpinRow.loss
  rw [Finset.inter_univ]
  congr 1
  ext x
  simp only [Finset.mem_sdiff,Finset.mem_inter]
  grind

end PlanarCost

end ExactHubbard.Coherent
