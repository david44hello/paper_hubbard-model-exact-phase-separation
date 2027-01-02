-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarMoments
public import ExactHubbard.WideFirst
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

def lostAt (p l : ℕ) [NeZero p] (F : Family (Fin n) L) (τ : ℝ) (Y : Region .d2 L) :
    Moment L p l := fun P ω =>
  (raw P F ω).localTrace (Y \ partNoReadRegion τ P Finset.univ ω)

lemma finite_lostAt (p l : ℕ) [NeZero p] (F : Family (Fin n) L) (τ : ℝ) (Y : Region .d2 L) :
    FiniteMean F (lostAt p l F τ Y) := by
  intro P
  exact integrable_part_by_region τ P Finset.univ
    (fun Ω ω => mass P F ω * (raw P F ω).localTrace (Y \ Ω)) fun Ω => trace_integral P F _

structure SingleSample (T : SpinTable .d2 L) (p l q : ℕ) [NeZero p]
    (F : Family (Fin n) L) (Z : Region .d2 L) (K : Cells .d2 L R w)
    (W : Window) (μ δ τ η : ℝ) : Prop where
  positions : ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2
  loss : ∀ Y, T.avg (fun e => e.loss Finset.univ Y) = familyMean p l F (lostAt p l F τ Y)
  bad : ∀ z, T.avg (fun e => e.bad K η (enlarged .d2 L q z)) = labelBad p l q K τ η F z
  empty : ∀ z, T.avg (fun e => e.empty K η (enlarged .d2 L q z)) = labelEmpty p l q K τ η F z
  layer : ∀ A I, T.avg (fun e => e.bill W q R μ δ Z A I) = familyPrice p l W q R μ δ τ Z A F I

lemma all_positions {T : SpinTable .d2 L}
    (h : ∀ Y : Region .d2 L, T.avg (fun e => e.post.mean (FamilySample.indicator Y)) =
      familyMean p l F (fun P ω => holeMean P F ω (FamilySample.indicator Y))) :
    ∀ u, T.avg (fun e => e.post.mean u) = ∑ k, ∑ a, u (holes a) * ‖coord F k a‖^2 := by
  let b := FamilySample.indicator (d := .d2) (L := L)
  have hh (Y : Region .d2 L) :
      T.ν.mean (fun i => (T.row i).post.mean (b Y)) =
        ∑ k, ∑ a, b Y (holes a) * ‖coord F k a‖^2 := by
    refine (h Y).trans ?_
    unfold familyMean
    let π := uniformLaw (PartDraw .d2 L p l)
    exact (congrArg π.mean (funext fun P => (integral_holeMean P F (b Y)).2)).trans
      (π.mean_const _)
  intro u
  have hsum (V : Region .d2 L) : ∑ Y, u Y * b Y V = u V := by simp [b,FamilySample.indicator]
  have hl (i : Fin T.n) : (T.row i).post.mean u =
      ∑ Y, u Y * (T.row i).post.mean (b Y) := by
    simp_rw [← Law.mean_scale,← Law.mean_sum,hsum]
  unfold SpinTable.avg
  simp_rw [hl,Law.mean_sum,Law.mean_scale,hh,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← mul_assoc,← Finset.sum_mul,hsum]

set_option maxHeartbeats 1800000 in
theorem single_sample (p l q : ℕ) [NeZero p] (hf : nsq F = 1) (Z : Region .d2 L)
    (K : Cells .d2 L R w) (W : Window) (μ δ τ η : ℝ) :
    ∃ T : SpinTable .d2 L, SingleSample T p l q F Z K W μ δ τ η := by
  let A := Region .d2 L
  let V := Sites .d2 L
  let B := A ⊕ A ⊕ V ⊕ V ⊕ (A × A)
  let v : B → Moment L p l :=
    Sum.elim (fun Y P ω => holeMean P F ω (FamilySample.indicator Y)) <|
    Sum.elim (lostAt p l F τ) <|
    Sum.elim (fun z P ω => untruncBadCharge K (2*η) (partNoReadRegion τ P Finset.univ ω)
      (raw P F ω) (enlarged .d2 L q z)) <|
    Sum.elim (fun z P ω => untruncEmptyVolume K (2*η) (partNoReadRegion τ P Finset.univ ω)
      (raw P F ω) (enlarged .d2 L q z)) (fun t => priceMoment p l F W q R μ δ τ Z t.1 t.2)
  let u : B → SpinRow .d2 L → ℝ :=
    Sum.elim (fun Y e => e.post.mean (FamilySample.indicator Y)) <|
    Sum.elim (fun Y e => e.loss Finset.univ Y) <|
    Sum.elim (fun z e => e.bad K η (enlarged .d2 L q z)) <|
    Sum.elim (fun z e => e.empty K η (enlarged .d2 L q z)) (fun t e => e.bill W q R μ δ Z t.1 t.2)
  have hi : ∀ j, FiniteMean F (v j) := by
    rintro (Y|Y|z|z|⟨A,I⟩)
    · exact fun P => (integral_holeMean P F (FamilySample.indicator Y)).1
    · exact finite_lostAt p l F τ Y
    · exact fun P => bad_integral P F _ K _ _
    · exact fun P => empty_integral K _ _ _ P F
    · exact finite_price p l F W q R μ δ τ Z A I
  have he : ∀ j P ω (hp : 0 < mass P F ω), u j (spinRow P F ω τ hp) = v j P ω := by
    rintro (Y|Y|z|z|⟨A,I⟩) P ω hp
    · exact mean_holeLaw P F ω hp _
    · simp only [v,u,Sum.elim_inr,Sum.elim_inl,SpinRow.loss,spinRow,Finset.inter_univ,lostAt]
    · rfl
    · rfl
    · rfl
  obtain ⟨T,hT⟩ := exact_samples hf τ v hi u he
  exact ⟨T,all_positions (p := p) (l := l) (fun Y => hT (.inl Y)),
    fun Y => hT (.inr (.inl Y)),fun z => hT (.inr (.inr (.inl z))),
    fun z => hT (.inr (.inr (.inr (.inl z)))),fun A I => hT (.inr (.inr (.inr (.inr (A,I)))))⟩

end PlanarCost

end ExactHubbard.Coherent
