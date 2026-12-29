-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlainFull
public import ExactHubbard.PlainGeometry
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

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardSurface HubbardFerro
open HubbardDoping HubbardDoping.Body HubbardDoping.Spin
open WeakExchange WeakExchange.CellSurface WeakExchange.JointState WeakExchange.ReadingMatch
open WeakExchange.ReadingMatch.Plain SquareTJ SquareTJ.Statements2D
open SquareTJ.NoReadLaw2D
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate ComplexOrder Classical
open FixedU.Marginal
namespace PlanarCost
variable {L p l q n : ℕ} [NeZero L] [NeZero p] {R w τ η θ : ℝ} {f : Family (Fin n) L}
    {P : PartDraw .d2 L p l} {I : Region .d2 L}

open HotCubes
variable {O : Region .d2 L} {z : Sites .d2 L}

def coeff (w η : ℝ) := 240*w*cellsTypesConst .d2 w η
def emptyCoeff : ℝ := 240*2*8^2

set_option maxHeartbeats 1200000 in
lemma one_partition (hq : 2 ≤ q) (D : Grid .d2 L q) (hp : CellParams L p l)
    (hw : 24 ≤ w) (hr : 1 ≤ R) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R) (hL : 5*q ≤ L)
    (K : Cells .d2 L R w) (hk : K.k ≤ q) (hO : EitherSurface R w q O)
    (hz : z ∈ corners .d2 L q) (P : PartDraw .d2 L p l)
    (hn : ∀ t : ShiftDraw .d2 q, (snap O (t,P)).Nonempty)
    (hθ : 0 < θ) (hθ' : 2*θ < rhoStarConst .d2) (hη : 0 < η) (hη' : η ≤ cellsEta0 .d2 w θ)
    (hf : nsq f = 1) (τ : ℝ) :
    let π := RefCells.law .d2 hq
    let s := (q:ℝ)/R
    let Y := enlarged .d2 L q z
    let β := fullCellMean P f τ (fun r Ω => Outside.untruncBadCharge K η Ω r Y)
    let V := fullCellMean P f τ (fun r Ω => Outside.untruncEmptyVolume K η Ω r Y)
    π.mean (fun t => bad K θ O z f (t,P)) ≤ coeff w η/s * β ∧
    π.mean (fun t => empty K θ O z f (t,P)) ≤ emptyCoeff/s * V + w*coeff w η/s * β := by
  intro π s Y β V
  have hR := zero_lt_one.trans_le hr
  have hw0 : 0 < w := by linarith only [hw]
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hs0 : 0 < s := by unfold s; linarith only [hs,hw]
  have h40 : 40*w*R ≤ (q:ℝ) := by linarith only [(le_div_iff₀ hR).mp hs,mul_pos hw0 hR]
  have h80 : 80*w*R ≤ (L:ℝ) := by
    linarith only [h40,show (5:ℝ)*q ≤ L by exact_mod_cast hL,mul_pos hw0 hR]
  have hlL : 2*l ≤ L := by
    exact_mod_cast (show 2*(l:ℝ) ≤ L by linarith only [h80,hl,hR,mul_le_mul_of_nonneg_right hw1 hR.le])
  let B := badAt K τ η P f
  let A := emptyAt K τ η P f
  let C := cellsTypesConst .d2 w η
  let H := fun x => 2*A x+C*B x
  have hC : 0 ≤ C := (cellsTypesConst_pos .d2 hw0.le hη).le
  have hB : ∀ x, 0 ≤ B x := bad_nn K τ η P f
  have hH : ∀ x, 0 ≤ H x := fun x =>
    add_nonneg (mul_nonneg zero_le_two (empty_nn K τ η P f x)) (mul_nonneg hC (hB x))
  let U := fun t : ShiftDraw .d2 q => cubeActiveCells K q (snap O (t,P)) z
  have hpt (t : ShiftDraw .d2 q) :
      bad K θ O z f (t,P) ≤ C * ∑ x ∈ U t, B x ∧
      empty K θ O z f (t,P) ≤ w * ∑ x ∈ U t, H x := by
    have h := per_draw K hw1 hr h80 h40 hp hlL (hn t)
      (SquareTJ.WideStrip2D.snappedBoundary_cells hp hlL O (shiftSite t) P)
      (thick hp hq D.divides hw hr hl hs hO (t,P)) hθ hθ' hη hη' hf τ z
    refine ⟨h.1,h.2.trans ?_⟩
    rw [show Dim.d2.toNat-1 = 1 by rfl,pow_one]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (cubeEmptyShellCells_subset_cubeActiveCells hw1 K q (snap O (t,P)) z) fun x _ _ => hH x) hw0.le
  have hact := active hq D hp hw hr hl hs K hk hO hz P hn
  have hsum : (∑ x ∈ K.inside Y, B x) = β := sum_bad K τ η P f Y
  constructor
  · refine (π.mean_le fun t _ => (hpt t).1).trans ?_
    rw [Law.mean_scale]
    refine (mul_le_mul_of_nonneg_left (hact B hB) hC).trans_eq ?_
    rw [← hsum]
    unfold coeff C s Y
    ring
  · refine (π.mean_le fun t _ => (hpt t).2).trans ?_
    rw [Law.mean_scale]
    refine (mul_le_mul_of_nonneg_left (hact H hH) hw0.le).trans ?_
    have he : (∑ x ∈ K.inside Y, H x) = 2*(∑ x ∈ K.inside Y, A x) + C*β := by
      unfold H
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hsum]
    have hv : w^2 * (∑ x ∈ K.inside Y, A x) ≤ 8^2*V := empty_scaled K τ η P f hR hw0.le Y
    change w * (240*w/s * (∑ x ∈ K.inside Y, H x)) ≤ _
    rw [he]
    have ht := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 240*2/s)
    unfold emptyCoeff coeff C
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]

theorem labelEstimate : LabelEstimate := by
  refine ⟨emptyCoeff,by norm_num [emptyCoeff],?_⟩
  intro w hw θ hθ hθ'
  have hw0 : 0 ≤ w := by linarith only [hw]
  refine ⟨cellsEta0 .d2 w θ/2,half_pos (cellsEta0_pos .d2 hw0 hθ),?_⟩
  intro η hη hη'
  have hη2 : 0 < 2*η := by positivity
  have hηle : 2*η ≤ cellsEta0 .d2 w θ := by linarith only [hη']
  have hn : 0 ≤ coeff w (2*η) :=
    mul_nonneg (by positivity) (cellsTypesConst_pos .d2 hw0 hη2).le
  refine ⟨coeff w (2*η),w*coeff w (2*η),hn,mul_nonneg hw0 hn,?_⟩
  intro L p q l _ _ R τ hq _ hr hl hs hL hd hp K hk _ O hO hi z hz n f hf
  obtain ⟨D⟩ := grid_nonempty_of_dvd .d2 L q hd
  have hh (P : PartDraw .d2 L p l) := one_partition hq D hp hw (by linarith only [hr]) hl hs hL K
    (Nat.le_of_dvd D.positive hk) hO hz P (fun t => hi (t,P)) hθ hθ' hη2 hηle hf τ
  unfold LabelPrice
  dsimp only
  rw [as_shifts,as_shifts]
  let π := uniformLaw (PartDraw .d2 L p l)
  have h₁ := π.mean_le (fun P _ => (hh P).1)
  have h₂ := π.mean_le (fun P _ => (hh P).2)
  rw [Law.mean_scale] at h₁
  rw [Law.mean_add,Law.mean_scale,Law.mean_scale] at h₂
  exact ⟨h₁,h₂⟩

end PlanarCost

end ExactHubbard.Coherent
