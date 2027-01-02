-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FamilySample
public import ExactHubbard.RegisterWindow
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

open HubbardCoexistence.Phys.Plaquette
open Outside (unifSiteLaw untruncBadCharge)
variable [Mesh] {q : ℕ} {R w τ η : ℝ} {Z : Region d L} {f : ι → CWave d L}

def observedBad (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : ι → CWave .d3 L) (Y : Region .d3 L) : Observable .d3 L l τ := fun v s ω =>
  Outside.untruncBadCharge K (2*η) (lowExchangeRegion .d3 L l τ v Finset.univ s)
    (mixPair l v (mixRead l τ Finset.univ v s f) ω) Y

def observedEmpty (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : ι → CWave .d3 L) (Y : Region .d3 L) : Observable .d3 L l τ := fun v s ω =>
  Outside.untruncEmptyVolume K (2*η) (lowExchangeRegion .d3 L l τ v Finset.univ s)
    (mixPair l v (mixRead l τ Finset.univ v s f) ω) Y

def observedLoss (l : ℕ) (τ : ℝ) (Z : Region d L) (f : ι → CWave d L)
    (Y : Region d L) : Observable d L l τ := fun v s ω =>
  (mixPair l v (mixRead l τ Z v s f) ω).localTrace (Y \ lowExchangeRegion d L l τ v Z s)

lemma summable_bad (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : ι → CWave .d3 L) (Z Y : Region .d3 L) :
    SummableFamily l τ Z f (observedBad l K τ η f Y) := by
  intro v s
  unfold observedBad Outside.untruncBadCharge
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ fun a _ => summable_mixHitObs l τ R (2*η) f (K.large a) v s

lemma summable_empty (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : ι → CWave .d3 L) (Z Y : Region .d3 L) :
    SummableFamily l τ Z f (observedEmpty l K τ η f Y) := by
  intro v s
  unfold observedEmpty Outside.untruncEmptyVolume
  simp_rw [Finset.mul_sum]
  refine integrable_finsetSum _ fun a _ => ?_
  let φ := mixRead l τ Finset.univ v s f
  let p := mixPair l v φ
  let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
  have hΓ (x y) : Measurable fun ω => (p ω).Γ x y :=
    measurable_pauliPair_Γ (stdSign _) Finset.univ
      (χ := labelSpinor .d3 L l v) (labelSpinor_unit .d3 L l v)
      (measurable_labelSpinor (l := l) v) (F := labelList l v φ)
      (fun i X => (measurable_labelAmp_bounded v (φ i) X).1) x y
  have htr : Measurable fun ω => (p ω).localTrace (K.large a) :=
    Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun i _ =>
      Complex.continuous_re.measurable.comp (hΓ (x,i) (x,i))
  have he : MeasurableSet {ω | Outside.untruncEmpty R (2*η) Ω (p ω) (K.large a)} := by
    by_cases hc : ((K.large a ∩ Ω).card:ℝ) / R^Dim.d3.toNat ≤ 2*η
    · simpa only [Outside.untruncEmpty,hc,true_and] using
        (measurableSet_le htr (measurable_const (a := 2*η)))
    · simp [Outside.untruncEmpty,hc]
  have hi := ((integral_weight (l := l) v φ).1.mul_const (vol .d3 R (K.box a))).indicator he
  refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,mul_ite,mul_zero]
  rfl

lemma summable_loss (l : ℕ) (τ : ℝ) (Z : Region d L) (f : ι → CWave d L) (Y : Region d L) :
    SummableFamily l τ Z f (observedLoss l τ Z f Y) := by
  intro v s
  let φ := mixRead l τ Z v s f
  let B := Y \ lowExchangeRegion d L l τ v Z s
  refine (integrable_finsetSum Finset.univ fun i _ =>
    integrable_raw_localTrace (l := l) v (φ i) B).congr (Filter.Eventually.of_forall fun ω => ?_)
  exact ((mix_split l v φ ω).trace B).symm

lemma summable_price (l : ℕ) (τ : ℝ) (Z : Region .d3 L) (f : ι → CWave .d3 L)
    (W : Window) (R μ δ : ℝ) (I : Region .d3 L)
    (u : Sites .d3 L → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0:ℝ) 1) :
    SummableFamily l τ Z f (fun v s ω =>
      reducedPrice W R μ δ I u hu (mixedPairObs l τ Z f v s ω)) := by
  intro v s
  refine (integrable_finsetSum Finset.univ fun i _ =>
    scalar_integral l τ W R μ δ Z I u hu (f i) v s).congr (Filter.Eventually.of_forall fun ω => ?_)
  symm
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
