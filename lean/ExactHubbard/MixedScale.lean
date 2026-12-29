-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeanDefect
public import ExactHubbard.RegisterReduction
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
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open WeakExchange.Outside (scalePair)
open HubbardCoexistence.Phys.Plaquette
variable [Mesh] {R μ τ δ : ℝ}

omit [Mesh] in
lemma Weighted.scale {p : WeakExchange.Pair d L} {P : ι → WeakExchange.Pair d L}
    {t : ℝ} {w : ι → ℝ} (h : Weighted p P t w)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    Weighted (scalePair p u hu) (fun i => scalePair (P i) u hu) t w :=
  ⟨h.total,h.region,h.spin,(h.truncate u hu).kernel⟩

def mixedMean (l : ℕ) (τ : ℝ) (π : Law (Sites d L)) (Z : Region d L)
    (f : ι → CWave d L) (F : Observable d L l τ) :=
  π.mean fun v => ∑ s : Outcome d L l τ v,
    ∫ ω, mixWeight l v (mixRead l τ Z v s f) ω * F v s ω ∂allMeasure (Sites d L) (Sites d L)

def mixedPairObs (l : ℕ) (τ : ℝ) (Z : Region d L) (f : ι → CWave d L)
    (v : Sites d L) (s : Outcome d L l τ v) (ω : Sites d L → Label (Sites d L)) :=
  mixCut l v (lowExchangeRegion d L l τ v Z s) (mixRead l τ Z v s f) ω

def reducedPrice (W : Window) (R μ δ : ℝ) (A : Region d L)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (p : WeakExchange.Pair d L) :=
  let r := scalePair p u hu
  (1-δ) * r.excess W R μ A + (δ/4) * r.q W R A

def scalarPrice (l : ℕ) (τ : ℝ) (W : Window) (R μ δ : ℝ) (Z A : Region d L)
    (u : Sites d L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (y : CWave d L) :
    Observable d L l τ := fun v s ω =>
  reducedPrice W R μ δ A u hu
    (truncPair d L l v (lowExchangeRegion d L l τ v Z s) (readWave d L l τ v Z s y) ω)

lemma scalar_integral (l : ℕ) (τ : ℝ) (W : Window) (R μ δ : ℝ) (Z A : Region .d3 L)
    (u : Sites .d3 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) (y : CWave .d3 L) :
    SummableLabel l τ Z y (scalarPrice l τ W R μ δ Z A u hu y) := by
  intro v s
  have ht := integrable_spinLabelWeight_scalePair_truncPair (l := l) v
    (lowExchangeRegion .d3 L l τ v Z s) (readWave .d3 L l τ v Z s y) u hu W R μ A
  refine ((ht.2.2.2.const_mul (1-δ)).add (ht.2.1.const_mul (δ/4))).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [Pi.add_apply,scalarPrice,reducedPrice]
  ring

theorem mixed_price_eq (l : ℕ) (τ : ℝ) (W : Window) (R μ δ : ℝ) (Z A : Region .d3 L)
    (u : Sites .d3 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1)
    (f : ι → CWave .d3 L) (π : Law (Sites .d3 L)) :
    mixedMean l τ π Z f (fun v s ω => reducedPrice W R μ δ A u hu (mixedPairObs l τ Z f v s ω)) =
      ∑ i, labelMean .d3 L l τ π Z (f i) (scalarPrice l τ W R μ δ Z A u hu (f i)) := by
  unfold mixedMean labelMean
  rw [← Law.mean_sum]
  refine congrArg π.mean (funext fun v => ?_)
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_finsetSum _ (fun i _ => scalar_integral l τ W R μ δ Z A u hu (f i) v s)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  let φ := mixRead l τ Z v s f
  let Ω := lowExchangeRegion .d3 L l τ v Z s
  have hh := (mix_cut_split l v Ω φ ω).scale u hu
  dsimp only [mixedPairObs,reducedPrice]
  rw [mul_add,mul_left_comm _ (1-δ),mul_left_comm _ (δ/4),hh.q,hh.excess,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [φ,Ω,mixRead,scalarPrice,reducedPrice]
  ring

end ExactHubbard.Coherent
