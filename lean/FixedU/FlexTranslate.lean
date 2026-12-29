-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Adapted from [J] for scalar complex states.
module

public import WeakExchange.FlexMesh
public import FixedU.FlexTranslateHit
public import FixedU.FlexRefBad
import Mathlib

/-! # Translation covariance and localization of the full smooth bad charge -/

@[expose] public section
noncomputable section
namespace WeakExchange.Flex

open MeasureTheory HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping.Spin (Label)
open Outside (unifSiteLaw)
open GlueAverage
open GlueAverage.Defect (tr move labelsEquiv)

variable [Mesh] {L q l : ℕ} [NeZero L] {R w τ η : ℝ} {f g : CWave .d3 L}
    {K : Cells .d3 L R w} {r : Sites .d3 L}

/-- The full smooth reading tests the raw, untruncated matrix at threshold 2*η. -/
lemma WaveMove.obs_move (H : WaveMove r f g) (hk : K.offset = 0)
    (hr : r ∈ corners .d3 L K.k) (Y : Region .d3 L) (η : ℝ)
    (v : Sites .d3 L) (s : Outcome .d3 L l τ v) (ω : Sites .d3 L → Label (Sites .d3 L)) :
    betaObs l K τ η Finset.univ f Y v s ω =
      betaObs l K τ η Finset.univ g (move r Y) (r+v) (moveOutcome l τ r v s)
        (labelsEquiv (tr r) ω) := by
  unfold betaObs
  rw [move_low]
  exact (Defect.charge_move (H.gamma_move v s ω) (chi_move r f g v s ω) hk hr _ _ _).1

lemma WaveMove.bad_move (H : WaveMove r f g) (hk : K.offset = 0)
    (hr : r ∈ corners .d3 L K.k) (l : ℕ) (τ η : ℝ) (Y : Region .d3 L) :
    bad l K τ η f Y = bad l K τ η g (move r Y) :=
  H.mean_move _ _ (H.obs_move hk hr Y η)

/-- Integrability of each single test permits interchanging the label integral
and the finite sum over cells, without a normalization assumption on f. -/
lemma bad_eq_sum_hit (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ)
    (f : CWave .d3 L) (Y : Region .d3 L) :
    bad l K τ η f Y = ∑ z ∈ K.inside Y, hit l τ R (2*η) f (K.large z) := by
  unfold bad hit labelMean
  rw [← Law.mean_sum]
  refine congrArg (unifSiteLaw .d3 L).mean (funext fun v => ?_)
  rw [Finset.sum_comm (s := K.inside Y)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← integral_finsetSum (K.inside Y) fun z _ => summable_hitObs l τ R (2*η) f (K.large z) v s]
  simp only [betaObs,Outside.untruncBadCharge,Finset.mul_sum]
  rfl

lemma hit_nonneg (l : ℕ) (τ R η : ℝ) (f : CWave .d3 L) (B : Region .d3 L) :
    0 ≤ hit l τ R η f B := by
  unfold hit labelMean
  refine Finset.sum_nonneg fun v _ => mul_nonneg ((unifSiteLaw .d3 L).nonnegative v)
    (Finset.sum_nonneg fun s _ => integral_nonneg fun ω =>
      mul_nonneg (spinLabelWeight_nonneg ..) ?_)
  unfold hitObs
  dsimp only
  split
  · exact add_nonneg zero_le_one (Pair.localTrace_nonneg ..)
  · exact le_rfl

theorem sum_windows (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (l : ℕ) (τ η : ℝ) (f : CWave .d3 L) :
    (∑ z ∈ corners .d3 L q, bad l K τ η f (enlarged .d3 L q z)) ≤
      27 * bad l K τ η f Finset.univ := by
  simp_rw [bad_eq_sum_hit]
  exact Defect.sum_inside D K (fun z => hit l τ R (2*η) f (K.large z)) fun _ => hit_nonneg ..


/-- Shift covariance makes the mean cost the same on every translated
window. The occupancy sign can vary with both the shift and the sector. -/
theorem local_mean (D : Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (F : Sites .d3 L → CWave .d3 L)
    (H : ∀ t r, WaveMove r (F (t+r)) (F t)) {B : ℝ}
    (h : ∀ t, bad l K τ η (F t) Finset.univ ≤
      B * vol .d3 R (Finset.univ : Region .d3 L))
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    let ν := unifSiteLaw .d3 L
    ν.mean (fun t => bad l K τ η (F t) (enlarged .d3 L q a)) /
      vol .d3 R (enlarged .d3 L q a) ≤ B := by
  intro ν
  let G (z t : Sites .d3 L) := bad l K τ η (F t) (enlarged .d3 L q z)
  have hv (z) (hz : z ∈ corners .d3 L q) : ν.mean (G z) = ν.mean (G a) := by
    have hr : z-a ∈ corners .d3 L K.k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i =>
        hk.trans ((Finset.mem_filter.mp (Defect.corner_sub D.divides hz ha)).2 i)⟩
    refine Eq.trans ?_ (Defect.mean_perm (Equiv.addRight (z-a)) (G a))
    refine congrArg ν.mean (funext fun t => ?_)
    unfold G
    rw [Defect.move_enlarged D hL hz ha]
    exact ((H t (z-a)).bad_move hK hr l τ η _).symm
  have hsum (t) : (∑ z ∈ corners .d3 L q, G z t) ≤
      27 * (B * vol .d3 R (Finset.univ : Region .d3 L)) :=
    (sum_windows D K l τ η (F t)).trans (mul_le_mul_of_nonneg_left (h t) (by norm_num))
  have hs := (ν.mean_le (fun t _ => hsum t)).trans_eq (Law.mean_const _ _)
  rw [Law.mean_sum _ _ G, Finset.sum_congr rfl hv,Finset.sum_const,nsmul_eq_mul,← Defect.grid_volume D] at hs
  have hn : 0 < ((corners .d3 L q).card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,ha⟩)
  have hq := D.positive
  change ν.mean (G a) / vol .d3 R (enlarged .d3 L q a) ≤ B
  rw [Defect.window_volume D R hL ha,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hs]

end WeakExchange.Flex
