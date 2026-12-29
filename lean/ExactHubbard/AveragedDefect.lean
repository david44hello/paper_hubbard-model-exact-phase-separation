-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegisterPrice
public import ExactHubbard.RegisterScale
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

open WeakExchange.Geometry CellSurface GlueAverage
open Marginal Marginal.RefCells
variable {m q n : ℕ} {R w τ η ξ δ : ℝ}
  {g : TJConf (V .d3 L) → ℝ} {u : V .d3 L → Occupation .d3 L → ℝ}

theorem average_defect (ht : IsEvenTorusSize L)
    (r : Recorded .d3 L n) (hg : IsLocalGauge (torusGraph 3 L) g)
    (hu : ∀ t, Spin.shiftSigns (d := .d3) t (u t))
    (D : WeakExchange.Grid .d3 L q) (K : Cells .d3 L R w)
    (hL : 3*q ≤ L) (hk : K.k ∣ q) (hK : K.offset = 0)
    (hR : 0 < R) (hτ : 0 < τ) (hv : ValidCellParams L m l)
    (H : ∀ [Mesh], ∀ t, mixBad l K τ η (coord (ensemble g hu (numbered r) t)) Finset.univ ≤
      ξ * vol .d3 R (Finset.univ : Region .d3 L))
    {a : Sites .d3 L} (ha : a ∈ corners .d3 L q) :
    badFraction hv hτ q K η (ensemble g hu (numbered r)) a ≤ ξ := by
  let V := vol .d3 R (enlarged .d3 L q a)
  let ν := Outside.unifSiteLaw .d3 L
  let A := PartSample Dim.d3.toNat L m l
  let G := ensemble g hu (numbered r)
  let F (ω : A) (t : Sites .d3 L) :=
    let _ := jitterMesh hv ω
    mixBad l K τ η (coord (G t)) (enlarged .d3 L q a) / V
  have hdiv (f : Sites .d3 L → ℝ) : ν.mean (fun t => f t / V) = ν.mean f / V := by
    simp only [Law.mean, Finset.sum_div, mul_div_assoc]
  have hcov (t x : Sites .d3 L) (i) :
      WaveMove x (coord (G (t+x)) i) (coord (G t) i) := by
    let h := (numbered_sectors r g i).choose
    have hp : ∀ η, (holes η).card ≠ h →
        LocalGauge.gauged g ((numbered r).ψ i) η = 0 := (numbered_sectors r g i).choose_spec
    exact Classical.choice (motion_covariant ht hp hg hu t x)
  have h₁ (ω : A) : ν.mean (F ω) ≤ ξ := by
    let _ := jitterMesh hv ω
    unfold F
    rw [hdiv]
    exact mix_local_mean D K hL hk hK hR (fun t => coord (G t)) hcov H ha
  have he (t : Sites .d3 L) :
      recordBeta hv hτ q K η (G t) a / V =
        (Fintype.card A:ℝ)⁻¹ * ∑ ω, F ω t := by
    rw [mesh_beta hv hτ q K η (G t) a]
    rw [div_eq_inv_mul _ (Fintype.card A:ℝ),mul_div_assoc,Finset.sum_div]
  change ν.mean (fun t => recordBeta hv hτ q K η (G t) a / V) ≤ ξ
  simp_rw [he]
  rw [Law.mean_scale, Law.mean_sum _ _ F]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ => h₁ ω)
    (by positivity : 0 ≤ (Fintype.card A:ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

end ExactHubbard.Coherent
