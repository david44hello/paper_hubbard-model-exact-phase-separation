-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SectorRead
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

open Join Restore HubbardDoping HubbardCoexistence.Phys.Measurement
open WeakExchange.CellSurface
variable {d : Dim} {L n p l q : ℕ} [NeZero L] [NeZero p]

open SquareTJ SquareTJ.Statements2D MeasureTheory
variable {R w τ : ℝ}

set_option maxHeartbeats 1600000 in
theorem planar_resolution (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n)
    (p l : ℕ) [NeZero p]
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → HubbardDoping.Spin.Label (Sites .d2 L)) →
      WeakExchange.Pair .d2 L → ℝ) :
    Planar.labelMean p l ((numbered ψ).waves g) F =
      Planar.labelMean p l (ψ.waves g) F := by
  unfold Planar.labelMean
  refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  let f := fun i => partLabelAmp P (ψ.waves g i) ω
  let f' := fun i => partLabelAmp P ((numbered ψ).waves g i) ω
  have ha : f' = resolve f := by
    change (fun i => fullHoleAmp (partCellOf P) ω (prepared (numbered ψ) g i)) =
      resolve (fun i => fullHoleAmp (partCellOf P) ω (prepared ψ g i))
    exact resolve_full (partCellOf P) ω (prepared_eq ψ g)
  have hw : holeWeight f' = holeWeight f := by rw [ha,resolve_weight]
  have hr : Planar.pairMean P ((numbered ψ).waves g) ω = Planar.pairMean P (ψ.waves g) ω := by
    change pauliPair (stdSign _) Finset.univ (partLabelSpinor P ω) (partLabelSpinor_unit P ω) f' = _
    rw [ha,resolve_pair]
    rfl
  change holeWeight f' * F P ω (Planar.pairMean P ((numbered ψ).waves g) ω) =
    holeWeight f * F P ω (Planar.pairMean P (ψ.waves g) ω)
  rw [hr,hw]

theorem measured_resolution (K : Cells .d2 L R w) (p l : ℕ) [NeZero p]
    (τ η : ℝ) (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n) (Y : Region .d2 L)
    (e : Bool) :
    Planar.measured p l K τ η ((numbered ψ).waves g) Y e =
      Planar.measured p l K τ η (ψ.waves g) Y e :=
  planar_resolution g ψ p l _

theorem excess_resolution (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ)
    (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n) (z : V .d2 L) :
    Planar.excess p l q W R ((numbered ψ).waves g) z =
      Planar.excess p l q W R (ψ.waves g) z := by
  rw [Planar.excess,Planar.excess,number_weighted,planar_resolution]

theorem gamma_resolution (p p₁ l l₁ q : ℕ) [NeZero p] [NeZero p₁] (W : Window)
    (K : Cells .d2 L R w) (τ η C₂ : ℝ) (g : TJConf (V .d2 L) → ℝ)
    (ψ : Recorded .d2 L n) (z : V .d2 L) :
    Planar.gamma p p₁ l l₁ q W K τ η C₂ ((numbered ψ).waves g) z =
      Planar.gamma p p₁ l l₁ q W K τ η C₂ (ψ.waves g) z := by
  rw [Planar.gamma,Planar.gamma,number_five,measured_resolution,excess_resolution]

end ExactHubbard.Coherent
