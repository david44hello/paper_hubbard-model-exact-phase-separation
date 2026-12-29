-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MixedDefect
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexOrder Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette GlueAverage CellSurface
open GlueAverage.Defect (cut_budget)
open Outside (unifSiteLaw untruncBadCharge)
variable [Mesh] {q : ℕ} {R w μ τ η δ ξ c c₀ cp C₂ b : ℝ}
    {K : Cells .d3 L R w} {D : WeakExchange.Grid .d3 L q} {W : Window}
    {T : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}

lemma one_integral (l : ℕ) (W : Window) (R μ δ τ A B : ℝ) (f : CWave .d3 L) :
    SummableLabel l τ Finset.univ f (oneCost l W R μ δ τ A B f) := by
  intro v s
  let φ := readWave .d3 L l τ v Finset.univ s f
  let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
  have he := refEnergy_integrable l W R μ δ τ f v s
  have ht := integrable_raw_localTrace (l := l) v φ (Finset.univ \ Ω)
  have ha := (integral_spinLabelWeight (l := l) v φ).1
  refine ((he.add (ha.mul_const A)).add (ht.const_mul B)).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [oneCost,traceLoss,Pi.add_apply,φ,Ω]
  ring

lemma one_mean (l : ℕ) (W : Window) (R μ δ A B : ℝ) (hτ : 0 < τ) (f : CWave .d3 L) :
    labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ f (oneCost l W R μ δ τ A B f) =
      labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ f (refEnergyObs l W R μ δ τ f) +
      A * nsq f + B * Flex.refLoss l τ f := by
  let π := unifSiteLaw .d3 L
  let E := refEnergyObs l W R μ δ τ f
  let G : Observable .d3 L l τ := fun _ _ _ => A
  let H := traceLoss .d3 L l τ Finset.univ f Finset.univ
  have h₁ := refEnergy_integrable l W R μ δ τ f
  have h₂ : SummableLabel l τ Finset.univ f G := fun v s =>
    (integral_spinLabelWeight (l := l) v _).1.mul_const _
  have h₃ : SummableLabel l τ Finset.univ f (fun v s ω => E v s ω + G v s ω) := by
    intro v s
    simp_rw [mul_add]
    exact (h₁ v s).add (h₂ v s)
  have h₄ : SummableLabel l τ Finset.univ f (fun v s ω => B * H v s ω) := by
    intro v s
    refine ((integrable_raw_localTrace (l := l) v (readWave .d3 L l τ v Finset.univ s f)
      (Finset.univ \ lowExchangeRegion .d3 L l τ v Finset.univ s)).const_mul B).congr
      (Filter.Eventually.of_forall fun ω => ?_)
    exact mul_left_comm _ _ _
  exact (labelMean_add π Finset.univ f _ _ h₃ h₄).trans (congrArg₂ (· + ·)
    ((labelMean_add π Finset.univ f _ _ h₁ h₂).trans
      (congrArg (_ + ·) (labelMean_const (l := l) hτ π Finset.univ f A)))
    (labelMean_scale π Finset.univ f B H))

set_option maxHeartbeats 1300000 in
theorem mix_bad_le (hR : 1 ≤ R) (hw : 8 ≤ w) (hs : w ≤ 3*((q:ℝ)/R))
    (hc : 0 < c) (hc₀ : 0 < c₀) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hξ : 0 < ξ)
    (ht : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b c cp c₀ ξ T)
    (hη : 0 < η) (hτ : 0 < τ) (l : ℕ) (f : ι → CWave .d3 L) (hn : ∑ i, nsq (f i) = 1) :
    (c*c₀/2) * mixBad l K τ η f Finset.univ ≤
      (∑ i, labelMean .d3 L l τ (unifSiteLaw .d3 L) Finset.univ (f i)
        (refEnergyObs l W R μ δ τ (f i))) +
      ξ*vol .d3 R (Finset.univ : Region .d3 L) +
      (c*c₀/2 * Exterior.factor w η) * ∑ i, Flex.refLoss l τ (f i) := by
  let A := ξ*vol .d3 R (Finset.univ : Region .d3 L)
  let B := c*c₀/2 * Exterior.factor w η
  let F := fun i => oneCost l W R μ δ τ A B (f i)
  refine le_trans (b := ∑ i, labelMean .d3 L l τ (unifSiteLaw .d3 L)
    Finset.univ (f i) (F i)) ?_ ?_
  · rw [mixBad,← Law.mean_scale]
    unfold labelMean
    rw [← Law.mean_sum]
    refine Law.mean_le _ fun v _ => ?_
    rw [Finset.mul_sum,Finset.sum_comm (s := Finset.univ (α := ι))]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← integral_const_mul,← integral_finsetSum _ (fun i _ =>
      one_integral l W R μ δ τ A B (f i) v s)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => ?_)
      (integrable_finsetSum _ (fun i _ => one_integral l W R μ δ τ A B (f i) v s))
      (Filter.Eventually.of_forall fun ω =>
        mix_bad_point hR hw hs hc hc₀ hd hd' hξ ht hη f v s ω)
    refine mul_nonneg (by positivity) (mul_nonneg (holeWeight_nonneg _)
      (Finset.sum_nonneg fun a _ => ?_))
    split
    · refine add_nonneg zero_le_one (Finset.sum_nonneg fun x _ =>
        Finset.sum_nonneg fun i _ => ?_)
      exact (Complex.nonneg_iff.mp ((mixPair l v (mixRead l τ Finset.univ v s f) ω).positive.diag_nonneg
        (i := (x,i)))).1
    exact le_rfl
  · simp only [F,one_mean l W R μ δ A B hτ,Finset.sum_add_distrib,← Finset.mul_sum,hn,mul_one]
    exact le_rfl

end ExactHubbard.Coherent
