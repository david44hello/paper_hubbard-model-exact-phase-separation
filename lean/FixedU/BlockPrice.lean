-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

theorem oscillation_price (w ω : Finset V → ℝ) (H : Finset V) (B D : ℝ)
    (hw : ∀ S, 0 ≤ w S) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hcost : ∀ x ∈ H, ∑ S : Finset V, (if x ∈ S then (S.card : ℝ)^4 * w S else 0) ≤ B)
    (hz : ∀ S, Disjoint S H → ω S = 0) (hω : ∀ S, w S ≠ 0 → |ω S| ≤ D * (S.card : ℝ)^2) :
    (∑ S : Finset V, w S * ω S ^ 2) ≤ H.card * B * D^2 := by
  have hf_nonneg : ∀ (S : Finset V) (x : V),
      0 ≤ (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0) := fun S x ↦ by
    by_cases hx : x ∈ S
    · exact le_of_le_of_eq
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg S.card : 0 ≤ (S.card : ℝ)) 4) (hw S))
        (Eq.symm (ite_eq_left hx))
    · exact le_of_eq (Eq.symm (ite_eq_right hx))
  have hS : ∀ S : Finset V,
      w S * ω S ^ 2 ≤ (∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)) * D ^ 2 := by
    intro S
    have hrhs : 0 ≤ (∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)) * D ^ 2 :=
      mul_nonneg (Finset.sum_nonneg (fun x _ ↦ hf_nonneg S x)) (pow_nonneg hd 2)
    by_cases hwS : w S = 0
    · exact (le_of_eq (by rw [hwS, zero_mul] : w S * ω S ^ 2 = 0)).trans hrhs
    · by_cases hdisj : Disjoint S H
      · exact (le_of_eq
          (by rw [hz S hdisj, zero_pow two_ne_zero, mul_zero] : w S * ω S ^ 2 = 0)).trans hrhs
      · obtain ⟨x₀, hx₀S, hx₀H⟩ := Finset.not_disjoint_iff.mp hdisj
        have hsq : ω S ^ 2 ≤ (D * (S.card : ℝ) ^ 2) ^ 2 := by
          rw [← sq_abs (ω S)]
          exact pow_le_pow_left₀ (abs_nonneg (ω S)) (hω S hwS) 2
        have hsingle : (S.card : ℝ) ^ 4 * w S ≤
            ∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0) :=
          calc
            (S.card : ℝ) ^ 4 * w S =
                (if x₀ ∈ S then (S.card : ℝ) ^ 4 * w S else 0) :=
              Eq.symm (ite_eq_left hx₀S)
            _ ≤ ∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0) :=
              Finset.single_le_sum
                (f := fun x ↦ if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)
                (fun x _ ↦ hf_nonneg S x) hx₀H
        calc
          w S * ω S ^ 2 ≤ w S * (D * (S.card : ℝ) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (hw S)
          _ = ((S.card : ℝ) ^ 4 * w S) * D ^ 2 := by ring
          _ ≤ (∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)) * D ^ 2 :=
            mul_le_mul_of_nonneg_right hsingle (pow_nonneg hd 2)
  have hcard1 : (∑ _x ∈ H, (1 : ℝ)) = (H.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsumB : (∑ _x ∈ H, B) ≤ (H.card : ℝ) * B :=
    calc
      (∑ _x ∈ H, B) = ∑ _x ∈ H, ((1 : ℝ) * B) :=
        congrArg (fun f : V → ℝ ↦ ∑ x ∈ H, f x) (funext fun _ : V ↦ Eq.symm (one_mul B))
      _ = (∑ _x ∈ H, (1 : ℝ)) * B := (Finset.sum_mul H (fun _ ↦ (1 : ℝ)) B).symm
      _ ≤ (H.card : ℝ) * B := mul_le_mul_of_nonneg_right (le_of_eq hcard1) hb
  have hcomm :
      (∑ S : Finset V, ∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)) =
        ∑ x ∈ H, ∑ S : Finset V, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0) :=
    Finset.sum_comm
  calc
    (∑ S : Finset V, w S * ω S ^ 2) ≤
        ∑ S : Finset V, ((∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)) * D ^ 2) :=
      Finset.sum_le_sum (fun S _ ↦ hS S)
    _ = (∑ S : Finset V, ∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)) * D ^ 2 :=
      (Finset.sum_mul (Finset.univ : Finset (Finset V))
        (fun S : Finset V ↦ ∑ x ∈ H, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0))
        (D ^ 2)).symm
    _ = (∑ x ∈ H, ∑ S : Finset V, (if x ∈ S then (S.card : ℝ) ^ 4 * w S else 0)) * D ^ 2 :=
      congrArg (fun z : ℝ ↦ z * D ^ 2) hcomm
    _ ≤ (∑ _x ∈ H, B) * D ^ 2 :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum hcost) (pow_nonneg hd 2)
    _ ≤ H.card * B * D ^ 2 :=
      mul_le_mul_of_nonneg_right hsumB (pow_nonneg hd 2)

theorem block_price_scale (R J B D a s M : ℝ) (n : ℕ) (hR : 0 < R)
    (hJ : 0 < J) (ha : 0 < a) (hs : 0 < s) (hB : 0 ≤ B)
    (hscale : R^2 * J * R^n = 1)
    (hm : M ≤ (a*R)^n * (B*J) * (D/(s*R*a^n))^2) :
    R^2 * M ≤ B * D^2 / (R^2 * a^n * s^2) := by
  have hden : 0 < (s * R * a ^ n) ^ 2 :=
    pow_pos (mul_pos (mul_pos hs hR) (pow_pos ha n)) 2
  have hY : 0 < R ^ 2 * a ^ n * s ^ 2 :=
    mul_pos (mul_pos (pow_pos hR 2) (pow_pos ha n)) (pow_pos hs 2)
  have hRn : R ^ 2 * R ^ n = 1 / J :=
    eq_div_of_mul_eq hJ.ne'
      ((by ring : (R ^ 2 * R ^ n) * J = R ^ 2 * J * R ^ n).trans hscale)
  have hpoly : ∀ q : ℝ,
      R ^ 2 * (a ^ n * R ^ n * J * q) * (R ^ 2 * a ^ n * s ^ 2) =
        (R ^ 2 * R ^ n * J) * (q * (s * R * a ^ n) ^ 2) := fun _ ↦ by ring
  have hrearr : ∀ u v : ℝ,
      R ^ 2 * (u * (B * J) * v) = B * (R ^ 2 * (u * J * v)) := fun _ _ ↦ by ring
  have hfac : R ^ 2 * ((a * R) ^ n * J * (D / (s * R * a ^ n)) ^ 2) =
      D ^ 2 / (R ^ 2 * a ^ n * s ^ 2) := by
    refine eq_div_of_mul_eq hY.ne' ?_
    calc
      R ^ 2 * ((a * R) ^ n * J * (D / (s * R * a ^ n)) ^ 2) * (R ^ 2 * a ^ n * s ^ 2) =
          R ^ 2 * (a ^ n * R ^ n * J * (D ^ 2 / (s * R * a ^ n) ^ 2)) *
            (R ^ 2 * a ^ n * s ^ 2) := by
        rw [mul_pow a R n, div_pow D (s * R * a ^ n) 2]
      _ = (R ^ 2 * R ^ n * J) *
            ((D ^ 2 / (s * R * a ^ n) ^ 2) * (s * R * a ^ n) ^ 2) :=
        hpoly (D ^ 2 / (s * R * a ^ n) ^ 2)
      _ = 1 * D ^ 2 := by
        rw [hRn, one_div_mul_cancel hJ.ne', div_mul_cancel₀ (D ^ 2) hden.ne']
      _ = D ^ 2 := one_mul (D ^ 2)
  calc
    R ^ 2 * M ≤ R ^ 2 * ((a * R) ^ n * (B * J) * (D / (s * R * a ^ n)) ^ 2) :=
      mul_le_mul_of_nonneg_left hm (pow_nonneg hR.le 2)
    _ = B * (R ^ 2 * ((a * R) ^ n * J * (D / (s * R * a ^ n)) ^ 2)) :=
      hrearr ((a * R) ^ n) ((D / (s * R * a ^ n)) ^ 2)
    _ ≤ B * (D ^ 2 / (R ^ 2 * a ^ n * s ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_of_eq hfac) hB
    _ = B * D ^ 2 / (R ^ 2 * a ^ n * s ^ 2) :=
      (mul_div_assoc B (D ^ 2) (R ^ 2 * a ^ n * s ^ 2)).symm

end FixedU
