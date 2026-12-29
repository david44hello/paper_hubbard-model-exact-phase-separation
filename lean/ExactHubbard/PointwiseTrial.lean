-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegionTest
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

open Join Leaf Restore
variable {d : Dim} {L : ℕ} [NeZero L] {U a₀ μ p C₀ ε B : ℝ} {Z : Interaction d}
    {I J : SetOfSites d L}

def margin (U p C₀ ε : ℝ) (κ : V d L → ℝ) (I J : SetOfSites d L) :=
  -p * volume d U L - cost (d := d) U ε κ I -
    shortFactor d C₀ / polaronR d U^d.toNat * edgeSize (d := d) I J -
    2 * ε * regionVol (d := d) U (I ∪ J)ᶜ

lemma pure_avg {ψ : Vec d L} (hn : ‖ψ‖ = 1) (T : Op d L) :
    (Pure (d := d) ψ hn).avg T = expect T ψ := by
  change (∑ _ : Fin 1, expect T ψ) = _
  rw [Fin.sum_univ_one]

theorem point_trial (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (hg : Gap (d := d) I J) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (ψ : Vec d L) (hd : ∀ x ∉ I ∪ J, doubleOp x ψ = 0) :
    margin (d := d) U p C₀ ε κ I J * ‖ψ‖^2 ≤
      expect (grandTest Z U a₀ μ I κ) ψ + expect (grandTest Z U a₀ μ J 0) ψ +
      expect (layerTest (d := d) U (exchangeDensity d.toNat)
        (reducedSlope d U μ C₀) (I ∪ J)ᶜ) ψ := by
  by_cases hz : ψ = 0
  · simp [hz,expect]
  have hψ := norm_pos_iff.mpr hz
  let r := ‖ψ‖⁻¹
  let φ := (r:ℂ) • ψ
  have hn : ‖φ‖ = 1 := by simp [φ,r,norm_smul,hψ.ne']
  let F := Pure (d := d) φ hn
  have hc (x) (hx : x ∉ I ∪ J) : F.avg (doubleOp x) = 0 := by
    rw [pure_avg hn,expect]
    simp [φ,hd x hx]
  have he := shifted_trial h hl ha hg
    (show Same I F F from fun _ _ _ _ => rfl)
    (show Same J F F from fun _ _ _ _ => rfl) hc κ hk
  dsimp only at he
  rw [← grand_avg,← grand_avg,← layer_avg] at he
  simp only [F,pure_avg,φ,avg_smul,r,inv_pow] at he
  field_simp at he
  unfold margin
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem family_trial {ι : Type} [Fintype ι]
    (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity d.toNat| ≤ ε)
    (hg : Gap (d := d) I J) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (F : ι → Vec d L) (hd : ∀ i, ∀ x ∉ I ∪ J, doubleOp x (F i) = 0) :
    margin (d := d) U p C₀ ε κ I J * tested (d := d) 1 F ≤
      tested (d := d) (grandTest Z U a₀ μ I κ) F + tested (d := d) (grandTest Z U a₀ μ J 0) F +
      tested (d := d) (layerTest (d := d) U (exchangeDensity d.toNat)
        (reducedSlope d U μ C₀) (I ∪ J)ᶜ) F := by
  simp only [tested,expect_one (d := d),Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => point_trial h hl ha hg κ hk (F i) (hd i)

end ExactHubbard.Coherent
