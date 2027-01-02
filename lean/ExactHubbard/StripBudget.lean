-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.StripTerms
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U C₀ ε μ B : ℝ} {Z : Interaction d}

lemma scaled_volume (d : Dim) (hu : 0 < U) (n : ℝ) :
    polaronR d U ^ 2 * exchangeJ U * n = n / polaronR d U ^ d.toNat := by
  have hr := polaronR_pos d hu
  rw [eq_div_iff (pow_pos hr _).ne',mul_right_comm _ n,mul_right_comm _ (exchangeJ U),
    radius_identity d hu,exchangeJ]
  field_simp

namespace Strip
variable (T : Strip d L U) (f : Ensemble d L)

lemma charge_sum (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀) :
    ∑ S, T.charge f Z S ≤
      shortFactor d C₀ * exchangeJ U * (∑ x ∈ T.B, count f x) + ε * exchangeJ U * T.S.card := by
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have h₁ := short_sum T.S T.B (shortNorm Z L) (count f) (shortFactor d C₀ * exchangeJ U)
    (fun _ => onorm_nonneg _) (count_nonneg f)
    (by
      intro S hs hn
      have h : restrict Z.short L S ≠ 0 := fun hz => hn (by simp [shortNorm,hz,onorm])
      exact T.support S (le_of_not_gt fun hh => h ((hA.2.2.1 S).1 hh)) ((hA.1.1 S).1 h) hs)
    (fun x _ => Remove.short_moment hA hj hc x)
  have h₂ := touch_sum T.S (tailNorm Z L) (ε * exchangeJ U)
    (fun _ => onorm_nonneg _) (fun x _ => Remove.long_moment hA x)
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun S _ => by unfold charge; split <;> simp

lemma internal_total (hA : Z.BoundsAt U C₀ ε L) (hu : 0 < U) (hc : 0 ≤ C₀)
    (hr : 1 ≤ polaronR d U) (A : SetOfSites d L) :
    ∑ S ∈ A.powerset, internal (T.applyTo f) Z U S ≤
      ∑ S ∈ A.powerset, internal f Z U S +
        2 * shortFactor d C₀ * (∑ x ∈ T.B, count f x) +
        2 * ε * regionVol (d := d) U T.S := by
  have h := Finset.sum_le_sum (s := A.powerset) fun S _ => T.term_change f hA S
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
  have hs := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A.powerset)
    (fun S _ _ => T.charge_nn f Z S)).trans (T.charge_sum f hA hu hc)
  have h₁ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*polaronR d U^2 by positivity)
  have hn : 0 ≤ ∑ x ∈ T.B, count f x := Finset.sum_nonneg fun _ _ => count_nonneg _ _
  have h₂ := mul_le_mul_of_nonneg_right (exchange_scale d hu hr)
    (mul_nonneg (show 0 ≤ shortFactor d C₀ by unfold shortFactor; positivity) hn)
  have h₃ : polaronR d U^2 * exchangeJ U * T.S.card = regionVol (d := d) U T.S :=
    scaled_volume d hu _
  linarith only [h,h₁,h₂,congrArg (fun t : ℝ => 2*ε*t) h₃]

def removeCost (d : Dim) (B C₀ : ℝ) := B + 68*d.toNat + 2 * shortFactor d C₀

lemma total_fee (A : SetOfSites d L) : ∑ x ∈ A, T.fee f x ≤ ∑ x ∈ T.B, count f x := by
  unfold fee
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun _ _ _ => count_nonneg _ _)

/-- Defect removal at the cut, with a boundary cost independent of the
input ensemble and no restriction to a fixed electron sector. -/
theorem remove (hA : Z.BoundsAt U C₀ ε L) (hu : 24 ≤ U) (hc : 0 ≤ C₀)
    (hr : 1 ≤ polaronR d U) (hl : 3 ≤ L) (hm : μ ∈ Set.Icc (0:ℝ) B)
    (a₀ : ℝ) (κ : V d L → ℝ) (hk : ∀ x, κ x ≤ U/4) (A : SetOfSites d L) :
    (T.applyTo f).energy Z U a₀ μ A κ ≤
      f.energy Z U a₀ μ A κ + removeCost d B C₀ * (∑ x ∈ T.B, count f x) +
        2 * ε * regionVol (d := d) U T.S := by
  have hp : 0 < U := by linarith
  have hB := hm.1.trans hm.2
  rw [regional,regional,removeCost]
  linarith only [T.atom_total f hu hm a₀ κ hk A,T.link_total f hp hr hl A,
    T.internal_total f hA hp hc hr A,mul_le_mul_of_nonneg_left (T.total_fee f A)
      (show 0 ≤ B+68*d.toNat by positivity)]

end Strip

end ExactHubbard.Join
