-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarGain
public import ExactHubbard.PlanarTests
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

/-- A single choice of the spectral count works for every admissible
cell size and every recorded component. -/
theorem test_schedule {e : ℝ} (he : 0 < e) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ R : ℝ in atTop, ∀ (n s l q : ℕ), N ≤ n →
      1 ≤ l → 1 ≤ q → R ^ ((1:ℝ)/3+1/10) ≤ (l:ℝ) → (l:ℝ) ≤ R ^ (1-(1:ℝ)/10) →
      R ≤ (q:ℝ) → ∀ (W : Window), W.n = n → W.s = s → W.α = alphaMin2D → W.δ = 1/16 →
      ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise (1/10) R n s L →
      ∀ (p : ℕ) [NeZero p], CellParams L p l → Tests L p l q W R e := by
  obtain ⟨β,C,hβ,hC,h⟩ := square_gain
  let d := min (1/4) (e/C)
  have hd : 0 < d := by unfold d; positivity
  have hde : C*d ≤ e := (le_div_iff₀' hC).mp (min_le_right _ _)
  obtain ⟨k,hk,hgain⟩ := h 1810 (by norm_num) d hd (min_le_left _ _)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/d^3)
  refine ⟨max 1 N,le_max_left _ _,?_⟩
  filter_upwards [hgain k le_rfl] with R hR
  intro n s l q hn hl hq hl₀ hl₁ hr W hW hs hα hδ L _ ht heq p _ hp χ hχ hlip f
  have hn' : 1 ≤ d^3*(n:ℝ) := (div_le_iff₀' (by positivity : 0 < d^3)).mp
    (hN.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have h1 := hR n s l q hn' hl hq hl₀ hl₁ hr W hW hs hα hδ L ht heq p hp χ hχ hlip f
  have hg : 0 ≤ β*R^2*partRemainderXMean2DC p l k χ f :=
    mul_nonneg (mul_nonneg hβ.le (sq_nonneg _)) (partRemainderXMean2DC_nonneg ..)
  have hcost := add_nonneg (add_nonneg (Outside.weightedKinetic_nonneg R χ f)
    (Absorb.ZCase.weightedOccupation_nonneg χ f)) (mul_nonneg (sq_nonneg (((q:ℝ)/R)⁻¹))
      (Crude.occupation_nonneg .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) f))
  refine le_trans ?_ h1
  rw [neg_mul]
  exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hde hcost)) (by linarith only [hg])

end PlanarCost

end ExactHubbard.Coherent
