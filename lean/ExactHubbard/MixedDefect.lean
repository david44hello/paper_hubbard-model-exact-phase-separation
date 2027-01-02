-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JointKernel
public import ExactHubbard.CutPrice
public import FixedU.FlexRefRead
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

open HubbardCoexistence.Phys.Plaquette GlueAverage CellSurface
open GlueAverage.Defect (cut_budget)
open Outside (unifSiteLaw untruncBadCharge)
variable [Mesh] {q : ℕ} {R w μ τ η δ ξ c c₀ cp C₂ b : ℝ}
    {K : Cells .d3 L R w} {D : WeakExchange.Grid .d3 L q} {W : Window}
    {T : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}

def mixRead (l : ℕ) (τ : ℝ) (Z : Region d L) (v : Sites d L) (s : Outcome d L l τ v)
    (f : ι → CWave d L) := fun i => readWave d L l τ v Z s (f i)

def mixBad (l : ℕ) (K : Cells .d3 L R w) (τ η : ℝ) (f : ι → CWave .d3 L)
    (Y : Region .d3 L) : ℝ :=
  (unifSiteLaw .d3 L).mean fun v =>
    ∑ s : Outcome .d3 L l τ v,
      let φ := mixRead l τ Finset.univ v s f
      let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
      ∫ ω, mixWeight l v φ ω * untruncBadCharge K (2*η) Ω (mixPair l v φ ω) Y
        ∂allMeasure (Sites .d3 L) (Sites .d3 L)

def oneCost (l : ℕ) (W : Window) (R μ δ τ A B : ℝ) (f : CWave .d3 L) :
    Observable .d3 L l τ := fun v s ω =>
  refEnergyObs l W R μ δ τ f v s ω + A +
    B * traceLoss .d3 L l τ Finset.univ f Finset.univ v s ω

def weightedObs (l : ℕ) (τ : ℝ) (f : CWave .d3 L) (F : Observable .d3 L l τ) :
    Observable .d3 L l τ := fun v s ω =>
  spinLabelWeight .d3 L l v (readWave .d3 L l τ v Finset.univ s f) ω * F v s ω

lemma mix_bad_point (hR : 1 ≤ R) (hw : 8 ≤ w) (hs : w ≤ 3*((q:ℝ)/R))
    (hc : 0 < c) (hc₀ : 0 < c₀) (hd : 0 < δ) (hd' : δ ≤ 1/2) (hξ : 0 < ξ)
    (ht : Absorb.CubeBudget D W (fun _ : Unit => K) μ η C₂ b c cp c₀ ξ T)
    (hη : 0 < η) (f : ι → CWave .d3 L) (v : Sites .d3 L) (s : Outcome .d3 L l τ v)
    (ω : Sites .d3 L → Label (Sites .d3 L)) :
    let φ := mixRead l τ Finset.univ v s f
    let Ω := lowExchangeRegion .d3 L l τ v Finset.univ s
    let A := ξ*vol .d3 R (Finset.univ : Region .d3 L)
    let B := c*c₀/2 * Exterior.factor w η
    (c*c₀/2) * (mixWeight l v φ ω * untruncBadCharge K (2*η) Ω (mixPair l v φ ω) Finset.univ) ≤
      ∑ i, weightedObs l τ (f i) (oneCost l W R μ δ τ A B (f i)) v s ω := by
  intro φ Ω A B
  have hr : 0 < R := by linarith
  have hw' : 0 < w := by linarith
  have hwr : 1 ≤ w*R := one_le_mul_of_one_le_of_one_le (by linarith) hR
  have hraw := untruncBadCharge_pointwise_le hr hw' hwr (by positivity : 0 < 2*η)
    K Ω Finset.univ (mixPair l v φ ω) rfl
  dsimp only at hraw
  have hall : thicken .d3 (21*w*R) (Finset.univ : Region .d3 L) = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Crude.self_subset_thicken (by positivity)
      Finset.univ (Finset.mem_univ x)
  rw [hall,show 2*η/2 = η by ring] at hraw
  have he := cut_budget hr hs hc hc₀ hd hd' hξ ht (mixCut l v Ω φ ω)
  have hcost : (c*c₀/2) * untruncBadCharge K (2*η) Ω (mixPair l v φ ω) Finset.univ ≤
      (1-δ) * (mixCut l v Ω φ ω).excess W R μ Finset.univ +
        δ/4 * (mixCut l v Ω φ ω).q W R Finset.univ + A +
        B * (mixPair l v φ ω).localTrace (Finset.univ \ Ω) := by
    refine (mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ c*c₀/2)).trans ?_
    rw [mul_add,← mul_assoc]
    exact add_le_add_left he _
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hcost (show 0 ≤ mixWeight l v φ ω from holeWeight_nonneg _)).trans_eq ?_
  have h₁ := mix_cut_split l v Ω φ ω
  have h₂ := mix_split l v φ ω
  rw [mul_add,mul_add,mul_add,mul_left_comm _ (1-δ),h₁.excess,
    mul_left_comm _ (δ/4),h₁.q,mul_left_comm _ B,h₂.trace,h₂.total]
  rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [weightedObs,oneCost,refEnergyObs,traceLoss,φ,Ω,mixRead]
  ring

end ExactHubbard.Coherent
