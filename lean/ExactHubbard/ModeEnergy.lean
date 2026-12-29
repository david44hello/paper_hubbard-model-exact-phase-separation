-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.OrbitalShift
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {L n m : ℕ} [NeZero L]
  {T : Mode d L → Op d L} {ψ : Vec d L} {k B : ℝ}
  {Z : Interaction d} {U : ℝ} {F : Family d L}

lemma variational_scaled (H : Op d L) {φ : Vec d L}
    (hφ : φ ∈ electronSector (Mode d L) n) :
    ‖φ‖^2 * groundEnergy H (electronSector (Mode d L) n) ≤ expect H φ := by
  by_cases he : φ = 0
  · simp [he,expect]
  have hp := norm_pos_iff.mpr he
  have hn : ‖((‖φ‖⁻¹:ℝ):ℂ) • φ‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have hh := variational H ((electronSector _ n).smul_mem _ hφ) hn
  have hmul (c : ℝ) : expect H ((c:ℂ) • φ) = c^2 * expect H φ := by
    rw [expect,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,expect]
    ring
  rw [hmul,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm] at hh
  exact hh

lemma commute_bound (hF : ∀ x, siteMass F x ≤ B)
    (hc : ∀ p S, p.1 ∉ S → Commute (F S) (T p))
    (ht : ∀ p, onorm (d := d) (T p) ≤ 1) (p : Mode d L) :
    onorm (d := d) (total F * T p - T p * total F) ≤ 2*B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hF p.1) (by norm_num : (0:ℝ) ≤ 2))
  rw [total,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,siteMass,Finset.mul_sum]
  unfold onorm
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  split
  · rw [map_sub]
    apply (norm_sub_le _ _).trans
    have h₁ := (onorm_mul_le (F S) (T p)).trans
      (mul_le_of_le_one_right (onorm_nonneg _) (ht p))
    have h₂ := (onorm_mul_le (T p) (F S)).trans
      (mul_le_of_le_one_left (onorm_nonneg _) (ht p))
    rw [two_mul]
    exact add_le_add h₁ h₂
  · rename_i hs
    simp [(hc p S hs).eq]

lemma one_change (hF : ∀ x, siteMass F x ≤ B)
    (hc : ∀ p S, p.1 ∉ S → Commute (F S) (T p))
    (ht : ∀ p, onorm (d := d) (T p) ≤ 1)
    (hn : ‖ψ‖ = 1) (p : Mode d L) :
    expect (total F) (T p ψ) ≤ (⟪T p ψ,T p (total F ψ)⟫_ℂ).re + ‖T p ψ‖ * (2*B) := by
  have h := (bilin_cost (d := d) (total F * T p - T p * total F) (T p ψ) ψ).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (commute_bound hF hc ht p)
      (norm_nonneg ψ)) (norm_nonneg _))
  rw [hn,mul_one,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    inner_sub_right,Complex.sub_re] at h
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

theorem step_bound (hB : 0 ≤ B) (hF : ∀ x, siteMass F x ≤ B)
    (hc : ∀ p S, p.1 ∉ S → Commute (F S) (T p))
    (ht : ∀ p, onorm (d := d) (T p) ≤ 1)
    (hn : ‖ψ‖ = 1) (hp : (∑ p, LinearMap.adjoint (T p) * T p) ψ = (k:ℂ) • ψ)
    (hm : ∀ p, T p ψ ∈ electronSector (Mode d L) m) :
    k * (groundEnergy (total F) (electronSector (Mode d L) m) - expect (total F) ψ) ≤
      Real.sqrt (2*torusSites d L) * Real.sqrt k * (2*B) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun p _ =>
    (variational_scaled (total F) (hm p)).trans (one_change hF hc ht hn p)
  rw [← Finset.sum_mul,row_sq hp hn,Finset.sum_add_distrib,row_inner hp,
    ← Finset.sum_mul] at h
  rw [mul_sub,expect]
  exact sub_le_iff_le_add'.mpr (h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (row_norm hp hn) (by positivity)) _))

end ExactHubbard.Full
