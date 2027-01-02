-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarSample
public import ExactHubbard.PlanarLocalLoss
public import ExactHubbard.RowLoss
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable [NeZero p] [NeZero p₁] {W : Window}

open Outside (lossRegion)
variable {T : SpinTable .d2 L} {K : Cells .d2 L R w} {η δ₁ δ₂ : ℝ}

def planeBeta (T : SpinTable .d2 L) (K : Cells .d2 L R w) (η : ℝ) (q : ℕ) (a : Sites .d2 L) :=
  T.avg fun e => e.bad K η (enlarged .d2 L q a)

lemma planeBeta_nonneg (T : SpinTable .d2 L) (K : Cells .d2 L R w) (η : ℝ) (q : ℕ)
    (a : Sites .d2 L) : 0 ≤ planeBeta T K η q a := by
  refine T.ν.mean_nonneg fun i => Finset.sum_nonneg fun z _ => ?_
  split
  · exact add_nonneg zero_le_one (WeakExchange.Pair.localTrace_nonneg ..)
  exact le_rfl

def PlanarTraceBounds {ι : Type} [Fintype ι] (s : G.Record) (t : Draw .d2 G.q)
    (T : SpinTable .d2 L) (K : Cells .d2 L R w) (F : Heat.Family ι .d2 L) (C₂ η δ₁ δ₂ : ℝ)
    (β : Sites .d2 L → ℝ) : Prop :=
  let Z := (G.lowSide s t)ᶜ
  ∀ a ∈ corners .d2 L G.q, G.closeToEdge s .void 1 a →
    Heat.fiveEnergy .d2 R G.q F a ≤ C₂*((G.q:ℝ)/R)^2 →
    T.avg (fun e => cubeOcc e.raw G.grid R a - cubeOcc (e.cut Z) G.grid R a) ≤ δ₁ ∧
    β a ≤ T.avg (fun e => K.badCharge η (e.cut Z) (enlarged .d2 L G.q a)) + δ₂

def traceRate (l l₁ : ℕ) (R τ C₂ : ℝ) :=
  1/2 * lossRate l R τ * C₂ + 1/2 * lossRate l₁ R τ * C₂

set_option maxHeartbeats 1400000 in
theorem planar_trace (t : Draw .d2 G.q) {F : Heat.Family (Fin n) .d2 L}
    (hc : LayerConditions L p p₁ l l₁ G.q W R w m μ δ τ) (hr : 1 ≤ R) (hw : 1 ≤ w)
    (hη : 0 < η) (hs : 1000*w ≤ (G.q:ℝ)/R) (hl : (l:ℝ) ≤ R) (hl₁ : (l₁:ℝ) ≤ R)
    (h₁ : traceRate l l₁ R τ C₂ ≤ rhoStarConst .d2 * δ₁)
    (h₂ : PlanarCost.lossCoeff w η * (traceRate l l₁ R τ C₂ * ((G.q:ℝ)/R)^2) ≤ δ₂)
    (hT : Sample T p p₁ l l₁ G.q F (G.lowSide s t)ᶜ K W μ δ τ η) :
    G.PlanarTraceBounds s t T K F C₂ η δ₁ δ₂ (planeBeta T K η G.q) := by
  have hR := zero_lt_one.trans_le hr
  have hw' := zero_lt_one.trans_le hw
  have hq := (le_div_iff₀ hR).mp hs
  have hscale : 21*w*R+((104*l:ℕ):ℝ) ≤ G.q := by push_cast; nlinarith
  have hscale' : 21*w*R+((104*l₁:ℕ):ℝ) ≤ G.q := by push_cast; nlinarith
  unfold PlanarTraceBounds
  intro Z a ha hv hk
  let Y := lossRegion .d2 L G.q R w a
  have hY : Y ⊆ Z := (Outside.thicken_subset_five G.grid ha
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hscale)).trans (five_away G ha hv t)
  have hh : T.avg (fun e => e.loss Z Y) ≤ traceRate l l₁ R τ C₂ * ((G.q:ℝ)/R)^2 := by
    simp_rw [fun e => loss_eq e hY]
    rw [hT.loss]
    have hlq := hc.geometry.fine_small
    have hlq' := hc.geometry.fine_large
    have hle := fun j => mul_le_mul_of_nonneg_left hk
      (by exact mul_nonneg (div_nonneg partLossConst_pos.le (sq_nonneg _)) (sq_nonneg _) :
        0 ≤ lossRate j R τ)
    have hsmall := (one_loss G.grid K hc.small (by omega) hc.bigSmall hc.threshold hR
      hscale ha F).trans (hle l)
    have hlarge := (one_loss G.grid K hc.large (by omega) hc.bigLarge hc.threshold hR
      hscale' ha F).trans (hle l₁)
    unfold traceRate Y
    linarith only [hsmall,hlarge]
  constructor
  · have ht := T.ν.mean_le fun i _ => ((T.row i).count_loss G.grid hR hw' ha Z).2
    rw [Law.mean_scale] at ht
    have ht' := mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((G.q:ℝ)/R))
    rw [mul_right_comm _ δ₁] at ht'
    have := G.grid.positive
    exact le_of_mul_le_mul_left ((ht.trans hh).trans ht')
      (mul_pos (Sec1.rhoStarConst_pos .d2) (pow_pos (by positivity : 0 < (G.q:ℝ)/R) 2))
  have ht := T.ν.mean_le fun i _ => (T.row i).bad_loss hR hw'
    (one_le_mul_of_one_le_of_one_le hw hr) hη K (enlarged .d2 L G.q a) Z hY
  rw [Law.mean_add,Law.mean_scale] at ht
  have hf : 0 ≤ PlanarCost.lossCoeff w η :=
    mul_nonneg (by positivity) (zero_le_one.trans (Outside.one_le_cellBadConst .d2 hw'.le (by positivity)))
  exact ht.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hh hf).trans h₂))

end ExactHubbard.Layout
