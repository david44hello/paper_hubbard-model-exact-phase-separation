-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReferenceDraw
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

open FixedU.Spin Join Restore
variable {d : Dim} {L : ℕ} [NeZero L] {R U C₀ p μ a₀ ε δ b₁ : ℝ} {Z : Interaction d}
    {f f' F : Ensemble d L} {I B : Region d L}
open FullCharge GlueAverage CellSurface GluePrice
variable {q b l : ℕ} {w M : ℝ} {S : Region d L}

def walls (d : Dim) (C₀ : ℝ) :=
  (2 * wallRate d C₀ + refCoeff d C₀) * bondCoeff d

lemma spatial_average (hq : 2 ≤ q) (hp : CellParams L b l) (hd : q ∣ L) (hL : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hl : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hS : S ⊆ corners d L q) (hc : 0 ≤ C₀) (hM : 0 ≤ M) :
    let O := S.biUnion (cube q)
    let π := draws d L hq b l
    π.mean (fun a => spatialFee R C₀ M (left O a) (right (gap R w) O a)) ≤
      (walls d C₀ / R + M * shellCoeff d * w) * area q R O := by
  intro O π
  obtain ⟨h₁,h₂,h₃⟩ := mean_bounds hq hp hd hL hR hw hl hs hS
  have hc' := wall_nn d hc
  unfold spatialFee boundaryVol
  rw [Law.mean_add,Law.mean_add,Law.mean_scale,Law.mean_scale,Law.mean_scale]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₂ hc')
    (mul_le_mul_of_nonneg_left h₃ (add_nonneg hc' (refCoeff_nn d hc))))
    (mul_le_mul_of_nonneg_left h₁ hM)).trans_eq ?_
  unfold O walls
  ring

theorem surface_average (h : AllowedAt Z L U C₀ b₁ ε μ) (hl : Lowest Z U a₀ μ L p)
    (hr : R = polaronR d U) (hq : 2 ≤ q) (hp : CellParams L b l) (hd : q ∣ L) (h2 : 2*q < L)
    (hR : 1 ≤ R) (hw : 4 ≤ w) (hsmall : (l:ℝ) ≤ R) (hs : 1000*w ≤ (q:ℝ)/R)
    (hS : S ⊆ corners d L q) (hδ : δ ∈ Set.Icc (0:ℝ) 1)
    (hf : f'.energy Z U a₀ μ Finset.univ 0 ≤ (-p+δ)*volume d U L)
    (k : V d L → ℝ) (E : GlueAverage.Draw d L q b l → V d L → ℝ) (hM : 0 ≤ M)
    (hcap : seaBulkDefect d L R (reducedSlope d U μ C₀) + 2*ε + p ≤ M) :
    let O := S.biUnion (cube q)
    let π := draws d L hq b l
    let ρ := Exterior.law hq b l O
    (∀ a, 0 < π.weight a → ∀ t,
      let I := left O a
      let B := right (gap R w) O a
      margin (d := d) U p C₀ ε k I B ≤
        f.energy Z U a₀ μ I k + chargeEdge U f I +
        ((moved f' t).energy Z U a₀ μ B 0 + chargeEdge U (moved f' t) B) +
        (E a t + bulkError R (reducedSlope d U μ C₀) I B + bondFee d R I B)) →
    -p * ρ.mean (vol d R) - δ * volume d U L ≤
      ρ.mean (denseRhs f Z U a₀ μ ε (272*d.toNat) k) +
        π.mean (fun a => (Outside.unifSiteLaw d L).mean (E a)) +
        (walls d C₀ / R + M * shellCoeff d * w) * area q R O := by
  intro O π ρ he
  have hgap := (gap_bounds hR hw hsmall hs).1
  have hh := spatial_average hq hp hd h2 hR hw hsmall hs hS h.positive.le hM
  have each (a) (ha : 0 < π.weight a) :=
    reference_draw h hl hr (GlueAverage.disjoint hp (Nat.le_succ_of_le hgap) O a)
      hδ hf k (E a) M hcap (he a ha)
  have ht := π.mean_le each
  rw [Law.mean_add,Law.mean_scale,Law.mean_const,Law.mean_add,Law.mean_add] at ht
  unfold π at ht
  rw [mean_left hq b l O (vol d R),mean_left hq b l O (denseRhs f Z U a₀ μ ε (272*d.toNat) k)] at ht
  rw [sub_eq_add_neg]
  exact ht.trans (add_le_add le_rfl hh)

end ExactHubbard.Coherent
