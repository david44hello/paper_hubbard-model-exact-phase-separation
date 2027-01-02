-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FamilySample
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

def weightedHoles (l : ℕ) (v : Sites d L) (φ : ι → CWave d L)
    (ω : Sites d L → Label (Sites d L)) (w : Region d L → ℝ) :=
  ∑ i, ∑ X, w X * ‖labelAmp d L l v (φ i) ω X‖ ^ 2

def conditionalHoles (l : ℕ) (τ : ℝ) (Z : Region d L) (f : ι → CWave d L)
    (w : Region d L → ℝ) : Observable d L l τ := fun v s ω =>
  weightedHoles l v (mixRead l τ Z v s f) ω w / mixWeight l v (mixRead l τ Z v s f) ω

lemma weighted_mass (l : ℕ) (v : Sites d L) (φ : ι → CWave d L)
    (ω : Sites d L → Label (Sites d L)) (w : Region d L → ℝ) :
    mixWeight l v φ ω * (weightedHoles l v φ ω w / mixWeight l v φ ω) =
      weightedHoles l v φ ω w := by
  by_cases hz : mixWeight l v φ ω = 0
  · have hi (i) : spinLabelWeight d L l v (φ i) ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => spinLabelWeight_nonneg ..)).mp
        ((mix_weight l v φ ω).symm.trans hz) i (Finset.mem_univ i)
    have hx (i) (X) : ‖labelAmp d L l v (φ i) ω X‖^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (hi i) X (Finset.mem_univ X)
    simp [hz,weightedHoles,hx]
  exact mul_div_cancel₀ _ hz

lemma sum_holes_integrable (l : ℕ) (v : Sites d L) (φ : ι → CWave d L) (w : Region d L → ℝ) :
    Integrable (fun ω => weightedHoles l v φ ω w) (allMeasure (Sites d L) (Sites d L)) :=
  integrable_finsetSum _ fun i _ => (integral_labelAmp_holes_expect (l := l) v (φ i) w).1

lemma summable_conditional (l : ℕ) (τ : ℝ) (Z : Region d L) (f : ι → CWave d L)
    (w : Region d L → ℝ) : SummableFamily l τ Z f (conditionalHoles l τ Z f w) := by
  intro v s
  simp only [conditionalHoles,weighted_mass]
  exact sum_holes_integrable l v _ w

theorem mean_conditional (l : ℕ) (hτ : 0 < τ) (π : Law (Sites d L)) (Z : Region d L)
    (f : ι → CWave d L) (w : Region d L → ℝ) :
    mixedMean l τ π Z f (conditionalHoles l τ Z f w) =
      ∑ i, ∑ η, w (holes η) * ‖f i η‖^2 := by
  unfold mixedMean
  simp only [conditionalHoles,weighted_mass]
  rw [← π.mean_const (∑ i, ∑ η, w (holes η) * ‖f i η‖^2)]
  refine congrArg π.mean (funext fun v => ?_)
  have h (s : Outcome d L l τ v) :
      (∫ ω, weightedHoles l v (mixRead l τ Z v s f) ω w ∂allMeasure (Sites d L) (Sites d L)) =
      ∑ i, ∑ η, w (holes η) * ‖mixRead l τ Z v s f i η‖^2 := by
    let φ := mixRead l τ Z v s f
    unfold weightedHoles
    rw [integral_finsetSum _ fun i _ => (integral_labelAmp_holes_expect (l := l) v (φ i) w).1]
    exact Finset.sum_congr rfl fun i _ => (integral_labelAmp_holes_expect (l := l) v (φ i) w).2
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Reading.lemma_8_2_wave_hole_weight_eq d hτ (parts_disjoint v) w (f i)

def posterior (l : ℕ) (v : Sites d L) (φ : ι → CWave d L)
    (ω : Sites d L → Label (Sites d L)) (hp : 0 < mixWeight l v φ ω) : Law (Region d L) where
  weight X := (∑ i, ‖labelAmp d L l v (φ i) ω X‖^2) / mixWeight l v φ ω
  nonnegative _ := div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp.le
  total := by
    rw [← Finset.sum_div,Finset.sum_comm]
    exact div_self hp.ne'

lemma posterior_mean (v : Sites d L) (φ : ι → CWave d L)
    (ω : Sites d L → Label (Sites d L)) (hp : 0 < mixWeight l v φ ω) (w : Region d L → ℝ) :
    (posterior l v φ ω hp).mean w = weightedHoles l v φ ω w / mixWeight l v φ ω := by
  simp only [Law.mean,posterior,div_mul_eq_mul_div,← Finset.sum_div,Finset.sum_mul,weightedHoles]
  rw [Finset.sum_comm]
  simp only [mul_comm (w _)]

lemma weighted_trace (v : Sites d L) (φ : ι → CWave d L)
    (ω : Sites d L → Label (Sites d L)) (u : Sites d L → ℝ) :
    mixWeight l v φ ω * Absorb.weightedTrace (mixPair l v φ ω) u =
      weightedHoles l v φ ω (fun X => ∑ x ∈ X, u x) := by
  have ht (x : Sites d L) := (mix_split l v φ ω).trace {x}
  simp only [WeakExchange.Pair.localTrace,Finset.sum_singleton] at ht
  unfold Absorb.weightedTrace weightedHoles
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm (mixWeight l v φ ω) (u _) _,ht,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (u _) (spinLabelWeight ..),← Finset.mul_sum]
  exact spinLabelWeight_mul_rawPair_trace v (φ i) ω u

theorem posterior_cube (D : WeakExchange.Grid d L q) (R : ℝ) (a : Sites d L)
    (v : Sites d L) (φ : ι → CWave d L) (ω : Sites d L → Label (Sites d L))
    (hp : 0 < mixWeight l v φ ω) :
    Absorb.cubeOcc (mixPair l v φ ω) D R a =
      (posterior l v φ ω hp).mean (fun X =>
        blockCount (D.χ a) X / (rhoStarConst d * ((q:ℝ)/R)^d.toNat)) := by
  have he : (posterior l v φ ω hp).mean (blockCount (D.χ a)) =
      Absorb.weightedTrace (mixPair l v φ ω) (fun x => D.χ a x ^ 2) := by
    rw [posterior_mean,div_eq_iff hp.ne',mul_comm]
    exact (weighted_trace v φ ω (fun x => D.χ a x ^ 2)).symm
  rw [Absorb.cubeOcc,← he]
  simp only [Law.mean,mul_div_assoc,Finset.sum_div]

end ExactHubbard.Coherent
