-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from the planar estimates listed in NOTICE. Earlier Apache-licensed portions retain that license.
module

public import ExactHubbard.SharpHops
public import FixedU.GainCaps
import all FixedU.GainInner
import all FixedU.GainLeading
import all FixedU.GainCaps
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 2200000

namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable [Mesh] {L : ℕ} [NeZero L] (l : ℕ) (v : T2 L) (Y : Finset (T2 L))
    (g : T2 L → Cfg (T2 L) → ℂ) (P : T2 L → ℕ → Prop)

open HubbardPlane (alpha0 alphaSharp kappaSharp)
local notation "μ" => allMeasure (T2 L) (T2 L)

variable (F : Fam L) (b : ℕ) (κ δ : ℝ)

/-- Internal energy remaining after a dipole correction. -/
def adjustedSharp (Z : Finset (T2 L)) :=
  (∫ ω, freeP l v (useCell l v Z κ) ω (amplAt l v Z (F Z) ω) ∂μ) -
    (1-δ/1024) * kappaSharp * ∫ ω, dipP b l v Z (useCell l v Z κ) ω (amplAt l v Z (F Z) ω) ∂μ
end SquareTJ.Large31

namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}

def freeMeanSharp (b l : ℕ) (κ δ : ℝ) (F : Fam L) :=
  volumeMean (fun v => ∑ Y, adjustedSharp l v F b κ δ Y)
end SquareTJ.Large31

namespace SquareTJ.Large31

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbar T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (alpha0)

variable {L : ℕ} [NeZero L]


local notation "μ" => allMeasure (T2 L) (T2 L)
variable [Mesh] {b l K : ℕ} {θ κ : ℝ} {F : Fam L}


variable {δ C T R : ℝ}

lemma free_capSharp (hd : 0 < δ) (hf : ∀ Y, IsHoleFamily Y (F Y))
    (ht : kinG F ≤ T) (hr : C*energyRate δ l ≤ δ)
    (hu : rowSum (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.free) ≤
      (1+2*δ) * ∑ v, ∑ Y, adjustedSharp l v F b (wallK l) δ Y +
      (L:ℝ)^2 * (C*energyRate δ l*kinG F)) :
    Covers (amount (bothAt b l (levels l) (lineTol l) (wallK l) F) Bill.free)
      ((1+2*δ)*freeMeanSharp b l (wallK l) δ F + δ*T) := by
  refine covers_of_mean ?_ (hu.trans ?_)
  · intro v Y
    exact integrable_finsetSum Finset.univ fun a _ => free_int b l (levels l) (lineTol l) (wallK l) F v Y a (hf Y)
  · unfold freeMeanSharp
    rw [mul_add,mul_left_comm ((L:ℝ)^2) (1+2*δ),volume_cancel]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul hr ht (kinG_nonneg _) hd.le) (sq_nonneg _))
end SquareTJ.Large31
