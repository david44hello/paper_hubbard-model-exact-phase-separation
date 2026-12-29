-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarKernel
public import FixedU.PlanarMaster
public import ExactHubbard.CutPrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]
variable {p l q n : ℕ} [NeZero p] {R μ m τ δ w η b cT cp c₀ C₂ ξ : ℝ}
    {D : WeakExchange.Grid .d2 L q} {W : Window} {K : Cells .d2 L R w}
    {T : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}

def badVolume (p l : ℕ) [NeZero p] (K : Cells .d2 L R w) (τ η : ℝ)
    (f : Family (Fin n) L) :=
  Planar.measured p l K τ η (fun i x => f x i) Finset.univ false

def lossCoeff (w η : ℝ) := (360 : ℝ)^Dim.d2.toNat * cellBadConst .d2 w (2*η)

theorem integral_costs (p l : ℕ) [NeZero p] (W : Window) (R μ τ : ℝ) (φ_C : CWave .d2 L) :
    ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) ∧
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := by
  let one : Sites .d2 L → ℝ := fun _ => 1
  let hone : ∀ x, one x ∈ Set.Icc (0 : ℝ) 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hi_ex : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partTruncPair P (partNoReadRegion τ P Finset.univ ω) φ_C ω).excess W R μ Finset.univ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P => by
    have hq := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).2.2.1
    have ht := (integrable_part_scalePair_noReadTrunc_all τ P Finset.univ φ_C one hone W R μ Finset.univ).1
    have hv : Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2))
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) :=
      integrable_part_by_region τ P Finset.univ
        (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (exchangeDensity 2 * (Ω₀.card : ℝ) / R ^ 2))
        fun Ω₀ => (integral_partSpinLabelWeight P φ_C).1.mul_const _
    refine ((hq.sub (ht.const_mul (R ^ 2 * μ))).add hv).congr (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    rw [scalePair_const_one_qbar, scalePair_const_one_localTrace]
    unfold Pair.excess
    rw [partTruncPair_Ω, Finset.inter_univ]
    change _ - _ + _ = partSpinLabelWeight P φ_C ω * (_ - _ + exchangeDensity 2 * ((partNoReadRegion τ P Finset.univ ω).card : ℝ) / R ^ 2)
    ring
  have hi_loss : ∀ P : PartDraw .d2 L p l,
      Integrable (fun ω => partSpinLabelWeight P φ_C ω *
        (partRawPair P φ_C ω).localTrace (partNoReadRegion τ P Finset.univ ω)ᶜ)
        (allMeasure (Sites .d2 L) (CellIndex .d2 p)) := fun P =>
    integrable_part_by_region τ P Finset.univ
      (fun Ω₀ ω => partSpinLabelWeight P φ_C ω * (partRawPair P φ_C ω).localTrace Ω₀ᶜ)
      fun Ω₀ => ((integrable_part_scalePair_rawPair_all P φ_C one hone W R μ Ω₀ᶜ).1).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [scalePair_const_one_localTrace])
  exact fun P => ⟨hi_ex P,hi_loss P⟩

theorem cut_budget (hR : 0 < R) (hw : 0 < w) (hwR : 1 ≤ w*R)
    (hη : 0 < η) (hcT : 0 < cT) (hc₀ : 0 < c₀)
    (hk : K.k ∣ q) (hk0 : K.offset = 0)
    (hcb : CubeBudget D W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ T)
    (r : WeakExchange.Pair .d2 L) (hr : r.Ω = Finset.univ) (Ω : Region .d2 L) :
    let J := (Finset.univ : Region .d2 L)
    (cT*c₀) * untruncBadCharge K (2*η) Ω r J ≤
      (r.restrictSupport Ω).excess W R μ J + ξ * vol .d2 R J +
      (cT*c₀ * lossCoeff w η) * r.localTrace Ωᶜ := by
  intro J
  let pt := r.restrictSupport Ω
  have h1 := badCharge_univ_le_sum_charge D.positive D.divides K hk hk0 W η C₂ pt
  have h2 : c₀ * ∑ Q ∈ corners .d2 L q, K.charge W η C₂ q pt Q ≤
      ∑ Q ∈ corners .d2 L q, T pt Q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun Q hQ => hcb.charge_le () pt Q hQ
  have h3 := hcb.sum_le_excess pt
  have h4 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h1 hc₀.le).trans h2) hcT.le
  have h5 := Coherent.untruncBadCharge_pointwise_le hR hw hwR (by positivity : 0 < 2*η)
    K Ω J r hr
  dsimp only at h5
  have hfull : thicken .d2 (21*w*R) J = Finset.univ :=
    Finset.eq_univ_of_forall fun x => Crude.self_subset_thicken (by positivity) J (Finset.mem_univ x)
  rw [show 2*η/2=η by ring,hfull] at h5
  change untruncBadCharge K (2*η) Ω r J ≤
    K.badCharge η pt J + lossCoeff w η * r.localTrace Ωᶜ at h5
  unfold J at *
  linarith only [h3,h4,mul_le_mul_of_nonneg_left h5 (mul_pos hcT hc₀).le]

end PlanarCost

end ExactHubbard.Coherent
