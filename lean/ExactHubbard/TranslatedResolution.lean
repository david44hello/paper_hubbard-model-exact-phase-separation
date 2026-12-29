-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CappedPlanar
public import ExactHubbard.PlanarAverage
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

open HubbardCoexistence.Phys.Measurement

def translate (t : Sites .d2 L) (ψ : Recorded .d2 L n) (g : TJConf (V .d2 L) → ℝ) (i : Fin n) :=
  translateWaveC t (ψ.waves g i)

lemma translate_resolved (t : Sites .d2 L) (ψ : Recorded .d2 L n) (g : TJConf (V .d2 L) → ℝ) :
    Resolved .d2 (fun i => WithLp.toLp 2 (translate t ψ g i))
      (fun i => WithLp.toLp 2 (translate t (numbered ψ) g i)) := by
  intro i x
  simp only [translate,translateWaveC,numbered_wave,holes_translateConf,mul_ite,mul_zero]
  rw [Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)]

set_option maxHeartbeats 1600000 in
theorem moves_resolved (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n)
    (t : Sites .d2 L) (p l : ℕ) [NeZero p]
    (F : PartDraw .d2 L p l → (CellIndex .d2 p → HubbardDoping.Spin.Label (Sites .d2 L)) →
      WeakExchange.Pair .d2 L → ℝ) :
    Planar.labelMean p l (translate t (numbered ψ) g) F =
      Planar.labelMean p l (translate t ψ g) F := by
  unfold Planar.labelMean
  refine congrArg (uniformLaw (PartDraw .d2 L p l)).mean (funext fun P => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  let f := fun i => partLabelAmp P (translate t ψ g i) ω
  let f' := fun i => partLabelAmp P (translate t (numbered ψ) g i) ω
  have ha : f' = resolve f := by
    change (fun i => fullHoleAmp (partCellOf P) ω (WithLp.toLp 2 (translate t (numbered ψ) g i))) =
      resolve (fun i => fullHoleAmp (partCellOf P) ω (WithLp.toLp 2 (translate t ψ g i)))
    exact resolve_full (partCellOf P) ω (translate_resolved t ψ g)
  have hw : holeWeight f' = holeWeight f := by rw [ha,resolve_weight]
  have hr : Planar.pairMean P (translate t (numbered ψ) g) ω = Planar.pairMean P (translate t ψ g) ω := by
    change pauliPair (stdSign _) Finset.univ (partLabelSpinor P ω) (partLabelSpinor_unit P ω) f' = _
    rw [ha,resolve_pair]
    rfl
  change holeWeight f' * F P ω (Planar.pairMean P (translate t (numbered ψ) g) ω) =
    holeWeight f * F P ω (Planar.pairMean P (translate t ψ g) ω)
  rw [hr,hw]



lemma translated_excess (g : TJConf (V .d2 L) → ℝ) (ψ : Recorded .d2 L n)
    (t : Sites .d2 L) (p l q : ℕ) [NeZero p] (W : Window) (R : ℝ) :
    Planar.excess p l q W R (translate t (numbered ψ) g) 0 =
      Planar.excess p l q W R (translate t ψ g) 0 := by
  let u := fun x : V .d2 L => chiHatQ q 0 (x-t)
  have h (f : CWave .d2 L) :
      Outside.weightedKinetic .d2 R (chiHatQ q 0) (translateWaveC t f) =
        Outside.weightedKinetic .d2 R u f :=
    weightedKinetic_translateWaveC_shift R t _ _ (fun x => by simp [u]) _
  rw [Planar.excess,Planar.excess,moves_resolved]
  simp only [translate,h,number_weighted]

end PlanarCost

end ExactHubbard.Coherent
