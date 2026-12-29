-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TranslatedResolution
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
open Join Restore
variable {g : TJConf (V .d2 L) → ℝ} {u : V .d2 L → Occupation .d2 L → ℝ}
  (ht : IsEvenTorusSize L) (hg : IsLocalGauge (torusGraph 2 L) g)
  (hu : ∀ t, FixedU.Spin.shiftSigns (d := .d2) t (u t)) (ψ : Recorded .d2 L n)

def shifted (g : TJConf (V .d2 L) → ℝ) (t : V .d2 L) :=
  projectedFamily (movedRecord (numbered ψ) (hu t)) g

def translatedFamily (g : TJConf (V .d2 L) → ℝ) (t : V .d2 L) : Family (Fin (Fintype.card
    (Slots .d2 L × Fin n))) L :=
  fun x => WithLp.toLp 2 (fun i => translate t (numbered ψ) g i x)

include ht hg in
theorem moves_corner (t Q : Sites .d2 L) :
    Moves Q (translatedFamily ψ g t) (shifted hu ψ g (t+Q)) := by
  have h₀ : Moves t (projectedFamily (numbered ψ) g) (translatedFamily ψ g t) :=
    fun i => ⟨1,by norm_num,by funext x; simp [translatedFamily,translate,projectedFamily]⟩
  exact h₀.difference (moves_of_numbered ht hg (hu (t+Q)) (numbered ψ) (numbered_sectors ψ g))

include ht hg in
theorem shifted_measure (t : Sites .d2 L) (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hd : q ∣ L) (K : Cells .d2 L R w) (hk : K.k ∣ q) (ho : K.offset = 0)
    (τ η : ℝ) (e : Bool) :
    measureOn p l K τ η e (shifted hu ψ g t) (cube q 0) =
      Planar.measured p l K τ η (translate t ψ g) (cube q 0) e := by
  have h := moves_corner ht hg hu ψ t 0
  rw [add_zero] at h
  have H := Moves.shift_corner hp hl hd K hk ho τ η h (by simp [corners])
  refine Eq.trans (b := Planar.measured p l K τ η (translate t (numbered ψ) g) (cube q 0) e) ?_ ?_
  · cases e
    · exact H.2
    · exact H.1
  unfold Planar.measured
  rw [moves_resolved]

end PlanarCost

end ExactHubbard.Coherent
