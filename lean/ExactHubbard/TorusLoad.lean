-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ComplexOccupancy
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

open FixedU.Marginal FixedU.Marginal.Reference
variable {d : Dim} {M : ℝ}

theorem load_bound (d : Dim) (hM : 0 < M) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧
    ∀ {R m : ℝ}, R₀ ≤ R → m ≤ M →
    ∀ {L n : ℕ} [NeZero L], IsEvenTorusSize L → R ≤ L →
    ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
    ∀ (f : Recorded d L n),
    let I := (Finset.univ : Region d L)
    load R I g f ≤ 2 * surfaceEnergy d R m I (amplitudes g f.ψ) + C * vol d R I := by
  obtain ⟨D,R₀,hD,hr,h⟩ := complex_cube_occupation d (show 0 < 1/(2*M+1) by positivity)
  have hd := Sec1.dim_toReal_pos d
  let C := 2*d.toReal + (2*M+1)*D
  refine ⟨C,R₀,by unfold C; positivity,hr,?_⟩
  intro R m hr' hm L n inst ht hsize g hg f I
  have hR : 0 < R := zero_lt_one.trans_le (hr.trans hr')
  have heq : cube L (0 : V d L) = I := by
    ext x; simp [I,cube,ZMod.val_lt]
  have hvol : ((L:ℝ)/R)^d.toNat = vol d R I := by
    rw [div_pow,vol,Finset.card_univ,card_site,Nat.cast_pow]
  have each (i : Fin n) :
      (2*M+1) * occupation d I (f.waves g i) ≤ R^2 * kinetic d I (f.waves g i) +
        (2*M+1)*D * vol d R I * ‖f.ψ i‖^2 := by
    have hocc := h (by have := ht.1; omega : 3 ≤ L) le_rfl hr'
      ((one_le_div hR).mpr hsize) (0 : V d L) (f.waves g i)
    have hnorm : nsq (f.waves g i) = ‖f.ψ i‖^2 := LocalGauge.nsq_gauged hg.sq_one (f.projected i)
    rw [heq,hvol,hnorm] at hocc
    have hm1 : 0 < 2*M+1 := by positivity
    have hu := mul_le_mul_of_nonneg_left hocc hm1.le
    rw [mul_add,← mul_assoc,mul_one_div_cancel hm1.ne',one_mul] at hu
    linarith only [hu]

  have bound (i : Fin n) : R^2 * kinetic d I (f.waves g i) + occupation d I (f.waves g i) ≤
      2 * surfaceEnergy d R m I (f.waves g i) + C * vol d R I * ‖f.ψ i‖^2 := by
    have hnorm : nsq (f.waves g i) = ‖f.ψ i‖^2 := LocalGauge.nsq_gauged hg.sq_one (f.projected i)
    have hOcc : 0 ≤ occupation d I (f.waves g i) := Finset.sum_nonneg fun _ _ => by positivity
    have hs := div_le_div_of_nonneg_right (singlets_linear ht I (f.waves g i)) (pow_nonneg hR.le d.toNat)
    have hx := Sec1.exchangeDensity_pos d
    have hpos : 0 ≤ exchangeDensity d.toNat / d.toReal *
        ((bonds d L I).card / (2:ℝ)) * ‖f.ψ i‖^2 / R^d.toNat := by positivity
    rw [hnorm] at hs
    have he := each i
    rw [surfaceEnergy,hnorm,sub_div]
    simp only [C,vol,div_eq_mul_inv] at he hs hpos ⊢
    linarith only [he,hs,hpos,mul_le_mul_of_nonneg_right hm hOcc]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => bound i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,f.unit,mul_one] at hs
  rw [sum_load,← surface_register,Finset.sum_add_distrib,← Finset.mul_sum]
  exact hs

end ExactHubbard.Coherent
