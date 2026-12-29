-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Charges
public import FixedU.Decay
public import FixedU.ADHH
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace
open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {U : ℝ}

structure Rotation (d : Dim) (L : ℕ) [NeZero L] where
  Y : Vec d L ≃ₗᵢ[ℂ] Vec d L
  W : Op d L

namespace Rotation
variable (B : Rotation d L)

def K (U : ℝ) : Op d L := (U : ℂ) • D d L + B.W

def Preserves : Prop :=
  ∀ h ≤ torusSites d L, ∀ ψ : Vec d L, B.Y ψ ∈ sectorH d L h ↔ ψ ∈ sectorH d L h

/-- Operator norm control, applied to every vector before conjugation. -/
def Residual (U : ℝ) : Prop :=
  ∀ ψ : Vec d L, ‖B.Y (hubbardModelOp (torusGraph d.toNat L) U ψ) -
    B.K U (B.Y ψ)‖ ≤ torusSites d L * remainder U * ‖ψ‖

def Projected (U : ℝ) (Z : Perturbation d) : Prop :=
  ∀ ψ ∈ projectedSpace (V d L), B.W ψ = Z.ham (exchangeJ U) L ψ

/-- One removal of a double occupation followed by filling an empty site.
The unnormalized component vectors carry the weights of the mixture. -/
def Removal (C : ℝ) : Prop :=
  ∀ h ≤ torusSites d L, ∀ j : ℕ, ∀ ψ ∈ sectorH d L h, Charge (d := d) (j+1) ψ →
  ∃ n : ℕ, ∃ φ : Fin n → Vec d L,
    (∀ i, φ i ∈ sectorH d L h ∧ Charge (d := d) j (φ i)) ∧
    (∑ i, ‖φ i‖^2) = ‖ψ‖^2 ∧
    (∑ i, expect B.W (φ i)) ≤ expect B.W ψ + 2 * C * ‖ψ‖^2

lemma K_expect (U : ℝ) (ψ : Vec d L) :
    expect (B.K U) ψ = U * expect (D d L) ψ + expect B.W ψ := by
  rw [K,expect,LinearMap.add_apply,LinearMap.smul_apply,inner_add_right,inner_smul_right,
    Complex.add_re,Complex.re_ofReal_mul]
  rfl

lemma error_bound (U : ℝ) (hr : B.Residual U) {ψ : Vec d L} (h1 : ‖ψ‖ = 1) :
    |expect (hubbardModelOp (torusGraph d.toNat L) U) ψ - expect (B.K U) (B.Y ψ)| ≤
      torusSites d L * remainder U := by
  let H := hubbardModelOp (torusGraph d.toNat L) U
  have bound := (norm_inner_le_norm (𝕜 := ℂ) (B.Y ψ) _).trans
    (mul_le_mul_of_nonneg_left (hr ψ) (norm_nonneg _))
  rw [B.Y.norm_map,h1,one_mul,mul_one,inner_sub_right,B.Y.inner_map_map] at bound
  have h := (Complex.abs_re_le_norm _).trans bound
  rw [Complex.sub_re] at h
  exact h

lemma on_projected {Z : Perturbation d} (he : B.Projected U Z) {ψ : Vec d L}
    (hp : ψ ∈ projectedSpace (V d L)) : B.K U ψ = Z.ham (exchangeJ U) L ψ := by
  rw [K,LinearMap.add_apply,LinearMap.smul_apply,D_projected hp,smul_zero,zero_add,he ψ hp]

end Rotation

lemma lower_homogeneous {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) {K : Submodule ℂ (Fock ι)} {ψ : Fock ι} (hK : ψ ∈ K) :
    groundEnergy A K * ‖ψ‖^2 ≤ expect A ψ := by
  by_cases h0 : ψ = 0
  · simp [h0,expect]
  have hn := norm_pos_iff.mpr h0
  let a : ℝ := ‖ψ‖⁻¹
  have hu : ‖(a : ℂ) • ψ‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by unfold a; positivity)]
    exact inv_mul_cancel₀ hn.ne'
  have hv := variational A (K.smul_mem (a : ℂ) hK) hu
  rw [expect,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul] at hv
  change groundEnergy A K ≤ ‖ψ‖⁻¹ * (‖ψ‖⁻¹ * expect A ψ) at hv
  rw [inv_mul_eq_div,inv_mul_eq_div,le_div_iff₀ hn,le_div_iff₀ hn] at hv
  simpa only [sq,mul_assoc] using hv

namespace Rotation
variable {B : Rotation d L} {C : ℝ} {Z : Perturbation d}

theorem sector_bound (hU : 4 * C ≤ U) (he : B.Projected U Z) (hd : B.Removal C)
    {h : ℕ} (hh : h ≤ torusSites d L) (j : ℕ) (ψ : Vec d L) (hp : ψ ∈ sectorH d L h)
    (hc : Charge (d := d) j ψ) :
    (Z.F (exchangeJ U) L h - U / 2 * j) * ‖ψ‖^2 ≤ expect B.W ψ := by
  induction j generalizing ψ with
  | zero =>
    have h0 := charge_zero_projected hc
    simp only [Nat.cast_zero, mul_zero, sub_zero, expect, he ψ h0]
    exact lower_homogeneous (Z.ham (exchangeJ U) L)
      (show ψ ∈ sectorP d L h from ⟨h0,hp⟩)
  | succ j ih =>
    obtain ⟨n,φ,hφ,hm,hb⟩ := hd h hh j ψ hp hc
    have hlow := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => ih (φ i) (hφ i).1 (hφ i).2)
    rw [← Finset.mul_sum,hm] at hlow
    push_cast
    linarith only [hlow,hb,mul_le_mul_of_nonneg_right hU (sq_nonneg ‖ψ‖)]

/-- The quantitative lower bound in Lemma 2.2 for an arbitrary superposition
in the electron sector. -/
theorem all_vectors (hU : 4*C ≤ U) (he : B.Projected U Z) (hd : B.Removal C)
    (hw : Commute (D d L) B.W) {h : ℕ} (hh : h ≤ torusSites d L)
    (ψ : Vec d L) (hp : ψ ∈ sectorH d L h) :
    Z.F (exchangeJ U) L h * ‖ψ‖^2 + U / 2 * expect (D d L) ψ ≤ expect (B.K U) ψ := by
  have each (j : Fin (torusSites d L+1)) :
      Z.F (exchangeJ U) L h * ‖slice (d := d) ψ j‖^2 -
        U/2 * expect (D d L) (slice (d := d) ψ j) ≤ expect B.W (slice (d := d) ψ j) := by
    have hc := charge_slice (d := d) ψ j
    rw [d_charge hc,← mul_assoc,← sub_mul]
    exact sector_bound hU he hd hh j _ (sector_slice hp j) hc
  have ht := Finset.sum_le_sum (s := Finset.univ) fun j _ => each j
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_mass_slice,
    sum_expect _ (Commute.refl _),sum_expect _ hw] at ht
  rw [K_expect]
  linarith only [ht]

theorem ground_K (hp : 0 < U) (hU : 4*C ≤ U) (he : B.Projected U Z) (hd : B.Removal C)
    (hw : Commute (D d L) B.W) {h : ℕ} (hh : h ≤ torusSites d L) :
    groundEnergy (B.K U) (sectorH d L h) = Z.F (exchangeJ U) L h := by
  obtain ⟨χ,hχ,hne⟩ := projected_nonzero d L h
  obtain ⟨ψ,hψ,h1,hg⟩ := exists_groundVector (B.K U) (sectorH d L h) ⟨χ,hχ.2,hne⟩
  obtain ⟨φ,hφ,h2,hf⟩ := exists_groundVector (Z.ham (exchangeJ U) L) _ (projected_nonzero d L h)
  apply le_antisymm
  · have hv := variational (B.K U) hφ.2 h2
    rw [expect,B.on_projected he hφ.1] at hv
    exact hv.trans_eq hf
  · have hv := all_vectors hU he hd hw hh ψ hψ
    rw [h1,one_pow,mul_one,hg] at hv
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (d_nonneg (d := d) ψ))).trans hv
end Rotation

end FixedU
