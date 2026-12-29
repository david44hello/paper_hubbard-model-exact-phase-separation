-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ReferenceDensity
public import ExactHubbard.StripAverage
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U C₀ B ε μ p a₀ η : ℝ} {Z : Interaction d}

lemma complement (d : Dim) (U : ℝ) (A : SetOfSites d L) :
    regionVol (d := d) U A + regionVol (d := d) U Aᶜ = volume d U L := by
  have h : A.card + Aᶜ.card = torusSites d L := by
    rw [← sites_card]; exact Finset.card_add_card_compl _
  rw [regionVol,regionVol,← add_div,← Nat.cast_add,h,volume]

lemma reference_out (h : AllowedAt Z L U C₀ B ε μ) {φ F : Ensemble d L}
    (hmean : MeanOf φ F) (hη : 0 ≤ η)
    (hφ : φ.energy Z U a₀ μ Finset.univ 0 ≤ (-p+η) * volume d U L)
    (hd : ∀ x, F.avg (doubleOp x) ≤ 2 * exchangeJ U) (A : SetOfSites d L) :
    F.energy Z U a₀ μ Aᶜ 0 ≤ -p * (volume d U L - regionVol (d := d) U A) +
      η*volume d U L + cutFee d U C₀ A := by
  have ht := part_mean h.interaction h.pos h.positive.le h.small.2 h.size Aᶜ a₀ μ hmean hd
  have hh := complement d U A
  have hn := torusSites_pos_real d (L := L)
  have hr := polaronR_pos d h.pos
  have he : (Aᶜ.card:ℝ) * ((-p+η) * volume d U L / torusSites d L) =
      (-p+η) * regionVol (d := d) U Aᶜ := by
    unfold volume regionVol
    field_simp
  have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hφ hn.le)
    (Nat.cast_nonneg (α := ℝ) Aᶜ.card)
  rw [he] at hb
  rw [show cutFee d U C₀ Aᶜ = cutFee d U C₀ A by rw [cutFee,cutFee,border_compl]] at ht
  have hv : 0 ≤ regionVol (d := d) U A := by unfold regionVol; positivity
  rw [show regionVol (d := d) U Aᶜ = volume d U L - regionVol (d := d) U A by linarith only [hh]] at hb
  linarith only [ht,hb,mul_nonneg hη hv]

lemma remove_nn (d : Dim) (hB : 1 ≤ B) (hc : 0 ≤ C₀) : 0 ≤ Strip.removeCost d B C₀ := by
  have hp : 0 < B := by linarith
  unfold Strip.removeCost shortFactor; positivity

lemma cut_nn (d : Dim) (hc : 0 ≤ C₀) : 0 ≤ cutConst d C₀ := by
  unfold cutConst shortFactor; positivity

theorem point_cost (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    (hB : 1 ≤ B) {φ : Ensemble d L} (hη : η ∈ Set.Icc (0:ℝ) 1)
    (hφ : φ.energy Z U a₀ μ Finset.univ 0 ≤ (-p+η) * volume d U L)
    (f : Ensemble d L) (κ : V d L → ℝ) (hk : ∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4))
    (A : SetOfSites d L) :
    let N := zone (d := d) A (⌈polaronR d U⌉₊+2)
    let C := Strip.removeCost d B C₀;
    -p * regionVol (d := d) U A ≤
      f.energy Z U a₀ μ A κ + cost (d := d) U ε κ A + η * volume d U L +
      C * (∑ x ∈ N, count f x) +
      (C * (vacancyDensity U φ + 2 / polaronR d U) + 4 * ε) * regionVol (d := d) U N +
      (3 * cutConst d C₀) * regionVol (d := d) U (border (d := d) A) := by
  obtain ⟨F,hF⟩ := ensemble_mean φ
  obtain ⟨hd,hb⟩ := density_bounds h.pos h.radius hF (doublon_ref h hl hη.2 hφ)
  have href := reference_out h hF hη.1 hφ hd A
  have hj := join_at h hl A κ hk f F
  have h₁ := mul_le_mul_of_nonneg_left (hb (clear A h.pos).B) (remove_nn d hB h.positive.le)
  have h₂ : regionVol (d := d) U (clear A h.pos).S ≤ regionVol (d := d) U (clear A h.pos).B :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (clear A h.pos).sub))
      (pow_pos (polaronR_pos d h.pos) _).le
  have h₃ := mul_le_mul_of_nonneg_left h₂ h.small.1
  dsimp only [cutFee,clear] at hj href h₁ h₃ ⊢
  linarith only [hj,href,h₁,h₃]

end ExactHubbard.Join
