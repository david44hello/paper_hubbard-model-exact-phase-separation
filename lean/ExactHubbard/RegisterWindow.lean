-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegisterMotion
import all WeakExchange.OutsideCells
import all WeakExchange.OutsideSurface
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
open Outside (unifSiteLaw untruncFull untruncEmpty untruncBad untruncBadCharge)
open GlueAverage
open GlueAverage.Defect (tr move labelsEquiv keepLabels mean_perm)
variable [Mesh] {q : ℕ} {R w τ η : ℝ} {f g : ι → CWave .d3 L}
    {K : Cells .d3 L R w} {r : Sites .d3 L}

def mixHitObs (l : ℕ) (τ R η : ℝ) (g : ι → CWave .d3 L) (B : Region .d3 L) :
    Observable .d3 L l τ := fun v s ω =>
  open Classical in
  let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
  let p := mixPair l v (mixRead l τ Finset.univ v s g) ω
  if untruncBad R η Ω p B then 1 + p.localTrace B else 0

/-- The charge on B averaged over the mesh translation, smooth outcomes and labels. -/
def mixHit (l : ℕ) (τ R η : ℝ) (g : ι → CWave .d3 L) (B : Region .d3 L) : ℝ :=
  (unifSiteLaw .d3 L).mean fun v =>
    ∑ s : Outcome .d3 L l τ v,
      ∫ ω, mixWeight l v (mixRead l τ Finset.univ v s g) ω * mixHitObs l τ R η g B v s ω
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)

lemma summable_mixHitObs (l : ℕ) (τ R η : ℝ) (g : ι → CWave .d3 L) (B : Region .d3 L) :
    ∀ v, ∀ s : Outcome .d3 L l τ v, Integrable
      (fun ω => mixWeight l v (mixRead l τ Finset.univ v s g) ω * mixHitObs l τ R η g B v s ω)
      (allMeasure (Sites .d3 L) (Sites .d3 L)) := by
  intro v s
  let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
  let φ := mixRead l τ Finset.univ v s g
  let p := fun ω => mixPair l v (mixRead l τ Finset.univ v s g) ω
  have hΓ (a b) : Measurable fun ω => (p ω).Γ a b := by
    exact measurable_pauliPair_Γ (stdSign _) Finset.univ
      (χ := labelSpinor .d3 L l v) (labelSpinor_unit .d3 L l v)
      (measurable_labelSpinor (l := l) v) (F := labelList l v φ)
      (fun i X => (measurable_labelAmp_bounded v (φ i) X).1) a b
  have htr : Measurable fun ω => (p ω).localTrace B :=
    Finset.measurable_sum B fun x _ => Finset.measurable_sum _ fun i _ =>
      Complex.continuous_re.measurable.comp (hΓ (x,i) (x,i))
  have hf : MeasurableSet {ω | untruncFull R η Ω (p ω) B} :=
    Outside.measurableSet_untruncFull_family R η Ω B (fun ω => (p ω).χ)
      (measurable_labelSpinor (l := l) v) (fun ω => (p ω).Γ) hΓ
  have he : MeasurableSet {ω | untruncEmpty R η Ω (p ω) B} := by
    by_cases hc : ((B ∩ Ω).card : ℝ) / R ^ Dim.d3.toNat ≤ η
    · simpa only [untruncEmpty,hc,true_and] using
        (measurableSet_le htr (measurable_const (a := η)))
    · simp [untruncEmpty,hc]
  have hb : MeasurableSet {ω | untruncBad R η Ω (p ω) B} := hf.compl.inter he.compl
  have hm : Measurable (mixHitObs l τ R η g B v s) :=
    Measurable.ite hb (measurable_const.add htr) measurable_const
  simp_rw [mix_weight,Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ => ?_
  have hi := (integral_spinLabelWeight (l := l) v (φ i)).1
  refine (hi.mul_const (1+(B.card:ℝ))).mono'
    (((measurable_spinLabelWeight (l := l) v (φ i)).mul hm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (spinLabelWeight_nonneg (l := l) v (φ i) ω)]
  refine mul_le_mul_of_nonneg_left ?_ (spinLabelWeight_nonneg ..)
  have ht := Outside.pair_localTrace_nonneg_le (p ω) B
  unfold mixHitObs
  dsimp only
  split
  · rw [abs_of_nonneg (add_nonneg zero_le_one ht.1)]
    exact add_le_add le_rfl ht.2
  · rw [abs_zero]
    positivity

lemma mix_bad_eq_sum_hit (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : ι → CWave .d3 L) (Y : Region .d3 L) :
    mixBad l K τ η f Y = ∑ z ∈ K.inside Y, mixHit l τ R (2*η) f (K.large z) := by
  unfold mixBad mixHit
  rw [← Law.mean_sum]
  refine congrArg (unifSiteLaw .d3 L).mean (funext fun v => ?_)
  rw [Finset.sum_comm (s := K.inside Y)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_finsetSum (K.inside Y) fun z _ => summable_mixHitObs l τ R (2*η) f (K.large z) v s]
  simp only [Outside.untruncBadCharge,Finset.mul_sum]
  rfl

lemma mix_hit_nonneg (l : ℕ) (τ R η : ℝ) (f : ι → CWave .d3 L) (B : Region .d3 L) :
    0 ≤ mixHit l τ R η f B := by
  unfold mixHit
  refine Finset.sum_nonneg fun v _ => mul_nonneg ((unifSiteLaw .d3 L).nonnegative v)
    (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
      mul_nonneg (holeWeight_nonneg _) ?_)
  unfold mixHitObs
  dsimp only
  split
  · exact add_nonneg zero_le_one (Pair.localTrace_nonneg ..)
  · exact le_rfl

theorem mix_sum_windows (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (l : ℕ) (τ η : ℝ) (f : ι → CWave .d3 L) :
    (∑ z ∈ corners .d3 L q, mixBad l K τ η f (enlarged .d3 L q z)) ≤
      27 * mixBad l K τ η f Finset.univ := by
  simp_rw [mix_bad_eq_sum_hit]
  exact Defect.sum_inside D K (fun z => mixHit l τ R (2*η) f (K.large z)) fun _ => mix_hit_nonneg ..


/-- Shift covariance makes the mean cost the same on every translated
window. The occupancy sign can vary with both the shift and the sector. -/
theorem mix_local_mean (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (F : Sites .d3 L → ι → CWave .d3 L)
    (H : ∀ t r i, WaveMove r (F (t+r) i) (F t i)) {B : ℝ}
    (h : ∀ t, mixBad l K τ η (F t) Finset.univ ≤
      B * vol .d3 R (Finset.univ : Region .d3 L))
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    let ν := unifSiteLaw .d3 L
    ν.mean (fun t => mixBad l K τ η (F t) (enlarged .d3 L q a)) /
      vol .d3 R (enlarged .d3 L q a) ≤ B := by
  intro ν
  let G (z t : Sites .d3 L) := mixBad l K τ η (F t) (enlarged .d3 L q z)
  have hv (z) (hz : z ∈ corners .d3 L q) : ν.mean (G z) = ν.mean (G a) := by
    have hr : z-a ∈ corners .d3 L K.k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
        hk.trans ((Finset.mem_filter.mp (Defect.corner_sub D.divides hz ha)).2 i)⟩
    refine Eq.trans ?_ (Defect.mean_perm (Equiv.addRight (z-a)) (G a))
    refine congrArg ν.mean (funext fun t => ?_)
    unfold G
    rw [Defect.move_enlarged D hL hz ha]
    exact (mix_bad_move (H t (z-a)) hK hr l τ η _).symm
  have hsum (t) : (∑ z ∈ corners .d3 L q, G z t) ≤
      27 * (B * vol .d3 R (Finset.univ : Region .d3 L)) :=
    (mix_sum_windows D K l τ η (F t)).trans (mul_le_mul_of_nonneg_left (h t) (by norm_num))
  have hs := (ν.mean_le (fun t _ => hsum t)).trans_eq (Law.mean_const _ _)
  rw [Law.mean_sum _ _ G, Finset.sum_congr rfl hv,Finset.sum_const,nsmul_eq_mul,← Defect.grid_volume D] at hs
  have hn : 0 < ((corners .d3 L q).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,ha⟩)
  have hq := D.positive
  change ν.mean (G a) / vol .d3 R (enlarged .d3 L q a) ≤ B
  rw [Defect.window_volume D R hL ha,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs]

end ExactHubbard.Coherent
