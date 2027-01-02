-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MixedScale
public import FixedU.FlexFiniteLabels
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

lemma measurable_weight (v : Sites d L) (φ : ι → CWave d L) :
    Measurable (mixWeight l v φ) := by
  simp only [show mixWeight l v φ = fun ω => ∑ i, spinLabelWeight d L l v (φ i) ω from rfl]
  exact Finset.measurable_sum _ fun i _ => measurable_spinLabelWeight v _

lemma integral_weight (v : Sites d L) (φ : ι → CWave d L) :
    Integrable (mixWeight l v φ) (allMeasure (Sites d L) (Sites d L)) ∧
    (∫ ω, mixWeight l v φ ω ∂allMeasure (Sites d L) (Sites d L)) = ∑ i, nsq (φ i) := by
  have hi := fun i => integral_spinLabelWeight (l := l) v (φ i)
  refine ⟨integrable_finsetSum _ fun i _ => (hi i).1,?_⟩
  simp only [mix_weight]
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  exact Finset.sum_congr rfl fun i _ => (hi i).2

lemma mixed_mass (l : ℕ) (hτ : 0 < τ) (π : Law (Sites d L)) (Z : Region d L)
    (f : ι → CWave d L) :
    mixedMean l τ π Z f (fun _ _ _ => 1) = ∑ i, nsq (f i) := by
  unfold mixedMean
  simp only [mul_one,(integral_weight ..).2]
  rw [← π.mean_const (∑ i, nsq (f i))]
  refine congrArg π.mean (funext fun v => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_readWave_nsq hτ v Z (f i)

def SummableFamily (l : ℕ) (τ : ℝ) (Z : Region d L) (f : ι → CWave d L)
    (F : Observable d L l τ) : Prop :=
  ∀ v s, Integrable (fun ω => mixWeight l v (mixRead l τ Z v s f) ω * F v s ω)
    (allMeasure (Sites d L) (Sites d L))

structure FamilySample (l : ℕ) (τ : ℝ) (Z : Region d L) (f : ι → CWave d L) where
  n : ℕ
  ν : Law (Fin n)
  v : Fin n → Sites d L
  s : ∀ i, Outcome d L l τ (v i)
  ω : Fin n → Sites d L → Label (Sites d L)
  positive : ∀ i, 0 < mixWeight l (v i) (mixRead l τ Z (v i) (s i) f) (ω i)

namespace FamilySample
variable (X : FamilySample l τ Z f)
def raw (i : Fin X.n) := mixPair l (X.v i) (mixRead l τ Z (X.v i) (X.s i) f) (X.ω i)
def cut (i : Fin X.n) := mixedPairObs l τ Z f (X.v i) (X.s i) (X.ω i)
def avg (F : Observable d L l τ) := X.ν.mean fun i => F (X.v i) (X.s i) (X.ω i)
def Exact (π : Law (Sites d L)) (F : Observable d L l τ) : Prop :=
  X.avg F = mixedMean l τ π Z f F
end FamilySample

/-- The label has one density summed over all components. All observables
are matched on the same outcomes of strictly positive density. -/
theorem finite_family_law {α : Type} [Fintype α] (hτ : 0 < τ)
    (π : Law (Sites d L)) (Z : Region d L) (hf : ∑ i, nsq (f i) = 1)
    (F : α → Observable d L l τ) (hi : ∀ j, SummableFamily l τ Z f (F j)) :
    ∃ X : FamilySample l τ Z f, ∀ j, X.Exact π (F j) := by
  let A := Σ v : Sites d L, Outcome d L l τ v
  let B := Sites d L → Label (Sites d L)
  let _ : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let ρ := allMeasure (Sites d L) (Sites d L)
  have : IsFiniteMeasure ρ := Flex.isFiniteMeasure_allMeasure d L
  let μ : Measure (A × B) := Measure.count.prod ρ
  let w (z : A × B) := π.weight z.1.1 *
    mixWeight l z.1.1 (mixRead l τ Z z.1.1 z.1.2 f) z.2
  have hm : Measurable w := measurable_from_prod_countable_right fun t =>
    (measurable_const (a := π.weight t.1)).mul (measurable_weight t.1
      (mixRead l τ Z t.1 t.2 f))
  have hn (z) : 0 ≤ w z := mul_nonneg (π.nonnegative _) (holeWeight_nonneg _)
  have hw : Integrable w μ := JointState.integrable_read_prod fun t =>
    (integral_weight (l := l) t.1 (mixRead l τ Z t.1 t.2 f)).1.const_mul (π.weight t.1)
  have hmass : (∫ z, w z ∂μ) = 1 := by
    rw [← hf,← mixed_mass l hτ π Z f]
    unfold μ
    rw [integral_prod _ hw,integral_count]
    dsimp [A,B,w,ρ]
    rw [Fintype.sum_sigma]
    simp only [mixedMean,Law.mean,integral_const_mul,Finset.mul_sum,mul_one]
  let G (j : α) (z : A × B) := F j z.1.1 z.1.2 z.2
  have hG (j) : Integrable (fun z => w z * G j z) μ := by
    refine JointState.integrable_read_prod fun t => ?_
    simp only [w,G,mul_assoc]
    exact (hi j t.1 t.2).const_mul (π.weight t.1)
  obtain ⟨n,ν,x,hx,he⟩ := Moments.weighted_law hm hn hw hmass G hG
  refine ⟨⟨n,ν,fun i => (x i).1.1,fun i => (x i).1.2,fun i => (x i).2,
    fun i => pos_of_mul_pos_right (hx i) (π.nonnegative _)⟩,?_⟩
  intro j
  refine (he j).trans ?_
  unfold μ
  rw [integral_prod _ (hG j),integral_count]
  dsimp [A,B,w,ρ,G]
  rw [Fintype.sum_sigma]
  simp only [mixedMean,Law.mean,mul_assoc,integral_const_mul,Finset.mul_sum]

end ExactHubbard.Coherent
