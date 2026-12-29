-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.JoinedCost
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

lemma volume_scale (d : Dim) (hu : 0 < U) (L : ℕ) :
    polaronR d U^2 * exchangeJ U * torusSites d L = volume d U L :=
  scaled_volume d hu _

lemma constant_cost (d : Dim) (L : ℕ) [NeZero L] (hu : 4 ≤ U) (he : ε ∈ Set.Icc (0:ℝ) 1) :
    cost (d := d) U ε (fun _ => U/4) (Finset.univ : SetOfSites d L) ≤ volume d U L := by
  have hp : 0 < U := by linarith
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hj' : exchangeJ U ≤ 1 := (div_le_one hp).mpr hu
  have h₁ : exchangeJ U * (U/4) = 1 := by unfold exchangeJ; field_simp
  rw [cost,Finset.sum_const,nsmul_eq_mul,sites_card]
  have hb : ε^2 * exchangeJ U ^ 2 ≤ 1 :=
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ he.1 he.2)).trans (pow_le_one₀ hj.le hj')
  calc
    _ = ε^2 * exchangeJ U ^ 2 * (polaronR d U ^ 2 * exchangeJ U * torusSites d L) *
        (exchangeJ U * (U/4)) := by ring
    _ ≤ _ := by
      rw [h₁,mul_one,volume_scale d hp]
      exact mul_le_of_le_one_left (div_nonneg (Nat.cast_nonneg _) (pow_pos (polaronR_pos d hp) _).le) hb

lemma doublon_ref (h : AllowedAt Z L U C₀ B ε μ) (hl : Lowest Z U a₀ μ L p)
    {φ : Ensemble d L} (hη : η ≤ 1)
    (hφ : φ.energy Z U a₀ μ Finset.univ 0 ≤ (-p+η) * volume d U L) :
    φ.avg (D d L) ≤ 2 * exchangeJ U * volume d U L := by
  have hu : 4 ≤ U := by linarith only [h.large]
  have hm := Remove.few_mixed d h.positive hu h.cost h.small h.interaction h.slope.1 hl
    (fun _ => U/4) (fun _ => ⟨by linarith,le_rfl⟩) φ
  have hc := constant_cost d L hu h.small
  have hv : 0 < volume d U L :=
    div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d h.pos) _)
  have hi : φ.energy Z U a₀ μ Finset.univ (fun _ => U/4) =
      φ.energy Z U a₀ μ Finset.univ 0 - polaronR d U^2 * (U/4) * φ.avg (D d L) := by
    rw [energy_formula,energy_formula,D,avg_sum]
    simp only [← Finset.mul_sum,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    ring
  have hD : 0 ≤ φ.avg (D d L) := by
    rw [D,avg_sum]; exact Finset.sum_nonneg fun _ _ => avg_double _ _
  have hk : 1 ≤ polaronR d U^2 := one_le_pow₀ h.radius
  have h₁ : U/4 * φ.avg (D d L) ≤ 2*volume d U L := by
    linarith only [hφ,hm,hi,hc,mul_le_mul_of_nonneg_right hη hv.le,
      le_mul_of_one_le_left (mul_nonneg (by linarith : 0 ≤ U/4) hD) hk]
  have hp := h.pos
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hs := mul_le_mul_of_nonneg_left h₁ hj.le
  rw [← mul_assoc,show exchangeJ U * (U/4) = 1 by unfold exchangeJ; field_simp,one_mul] at hs
  linarith only [hs]

def vacancyDensity (U : ℝ) (f : Ensemble d L) :=
  f.avg (localVacancies Finset.univ) / volume d U L

lemma density_nn (hu : 0 < U) (f : Ensemble d L) : 0 ≤ vacancyDensity U f := by
  rw [vacancyDensity,localVacancies,avg_sum]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => avg_empty f _)
    (div_nonneg (Nat.cast_nonneg _) (pow_pos (polaronR_pos d hu) _).le)

lemma density_bounds (hu : 0 < U) (hr : 1 ≤ polaronR d U)
    {φ F : Ensemble d L} (hmean : MeanOf φ F)
    (hφ : φ.avg (D d L) ≤ 2 * exchangeJ U * volume d U L) :
    (∀ x, F.avg (doubleOp x) ≤ 2*exchangeJ U) ∧
      ∀ A : SetOfSites d L, ∑ x ∈ A, count F x ≤
        (vacancyDensity U φ + 2/polaronR d U) * regionVol (d := d) U A := by
  have hn := torusSites_pos_real d (L := L)
  have hp := polaronR_pos d hu
  have hv : 0 < volume d U L := div_pos hn (pow_pos hp _)
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hR : exchangeJ U ≤ 1/polaronR d U := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : polaronR d U ≤ polaronR d U^2) hj.le).trans
      (exchange_scale d hu hr)
  constructor
  · intro x
    rw [hmean.double,div_le_iff₀ hn]
    exact hφ.trans (mul_le_mul_of_nonneg_left
      (div_le_self hn.le (one_le_pow₀ hr)) (by positivity))
  intro A
  simp_rw [count_eq,hmean.empty,hmean.double,Finset.sum_const,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_right hR hv.le
  have h₂ : φ.avg (D d L) ≤ 2 / polaronR d U * volume d U L :=
    hφ.trans (by rw [show 2/polaronR d U = 2*(1/polaronR d U) by ring]; linarith only [h₁])
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right h₂ hn.le) _)
    (Nat.cast_nonneg (α := ℝ) A.card)) ?_
  unfold vacancyDensity volume regionVol
  apply le_of_eq
  field_simp

end ExactHubbard.Join
