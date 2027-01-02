-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegisterEmpty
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

open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open Outside (unifSiteLaw untruncFull untruncEmpty untruncBad untruncEmptyVolume)
open GlueAverage
open GlueAverage.Defect (tr move labelsEquiv keepLabels mean_perm)
variable [Mesh] {q : ℕ} {R w τ η : ℝ} {f g : ι → CWave .d3 L}
    {K : Cells .d3 L R w} {r : Sites .d3 L}

/-- Empty volume obeys the same translation rule as the defect charge.
This uses the second component of charge_move for the mixed density. -/
lemma family_empty_cov (H : ∀ i, WaveMove r (f i) (g i))
    (v : Sites .d3 L) (s : Outcome .d3 L l τ v) (ω : Sites .d3 L → Label (Sites .d3 L))
    (hk : K.offset = 0) (hr : r ∈ corners .d3 L K.k) (Y : Region .d3 L) (η : ℝ) :
    let u := moveOutcome l τ r v s
    let ξ := labelsEquiv (tr r) ω
    let φ := mixRead l τ Finset.univ v s f
    let ψ := mixRead l τ Finset.univ (r+v) u g
    let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
    let Ω' := lowExchangeRegion .d3 L l τ (r+v) Finset.univ u
    mixWeight l v φ ω * untruncEmptyVolume K η Ω (mixPair l v φ ω) Y =
      mixWeight l (r+v) ψ ξ * untruncEmptyVolume K η Ω' (mixPair l (r+v) ψ ξ) (move r Y) := by
  intro u ξ φ ψ Ω Ω'
  have hw : mixWeight l v φ ω = mixWeight l (r+v) ψ ξ := by
    rw [mix_weight,mix_weight]
    exact Finset.sum_congr rfl fun i _ => (H i).weight_cov v s ω
  rw [← hw]
  by_cases hz : mixWeight l v φ ω = 0
  · rw [hz,zero_mul,zero_mul]
  have hh (x y : Sites .d3 L) (i j : Fin 2) :
      (mixPair l v φ ω).Γ (x,i) (y,j) = (mixPair l (r+v) ψ ξ).Γ (r+x,i) (r+y,j) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz)
    rw [mix_entry,hw,mix_entry]
    exact Finset.sum_congr rfl fun a _ => congrArg₂ (· * ·)
      (congrArg Complex.ofReal ((H a).weight_cov v s ω)) ((H a).gamma_move v s ω x y i j)
  have hc (x : Sites .d3 L) : (mixPair l (r+v) ψ ξ).χ (r+x) = (mixPair l v φ ω).χ x :=
    chi_move r 0 0 v s ω x
  have he : Ω' = move r Ω := move_low r v s
  rw [he]
  exact congrArg (_ * ·) (Defect.charge_move hh hc hk hr Ω Y η).2

lemma mix_empty_move (H : ∀ i, WaveMove r (f i) (g i)) (hk : K.offset = 0)
    (hr : r ∈ corners .d3 L K.k) (l : ℕ) (τ η : ℝ) (Y : Region .d3 L) :
    (unifSiteLaw .d3 L).mean (emptyAtMesh l K τ η f Y) =
      (unifSiteLaw .d3 L).mean (emptyAtMesh l K τ η g (move r Y)) := by
  unfold emptyAtMesh
  conv_rhs => rw [← mean_perm (tr r)]
  refine congrArg (unifSiteLaw .d3 L).mean (funext fun v => ?_)
  change (∑ s : Outcome .d3 L l τ v, _) = ∑ s : Outcome .d3 L l τ (r+v), _
  conv_rhs => rw [← (moveOutcome l τ r v).sum_comp]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← (keepLabels (tr r)).integral_comp']
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => family_empty_cov H v s ω hk hr Y (2*η))

end ExactHubbard.Coherent
