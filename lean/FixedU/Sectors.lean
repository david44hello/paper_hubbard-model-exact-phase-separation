-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Witness
public import FixedU.Transfer
public import HubbardCoexistence.Phys.Bridge.Lattice
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L]

theorem variational {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Module.End ℂ (Fock ι)) {K : Submodule ℂ (Fock ι)} {ψ : Fock ι} (hK : ψ ∈ K)
    (h1 : ‖ψ‖ = 1) : groundEnergy A K ≤ expect A ψ := by
  refine csInf_le ⟨-‖LinearMap.toContinuousLinearMap A‖, ?_⟩ ⟨ψ, hK, h1, rfl⟩
  rintro r ⟨χ, -, hχ, rfl⟩
  have hu : ‖⟪χ, A χ⟫_ℂ‖ ≤ ‖χ‖ * (‖LinearMap.toContinuousLinearMap A‖ * ‖χ‖) :=
    (norm_inner_le_norm χ (A χ)).trans (mul_le_mul_of_nonneg_left
    ((LinearMap.toContinuousLinearMap A).le_opNorm χ) (norm_nonneg _))
  rw [hχ, one_mul, mul_one] at hu
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).1]

abbrev Occupation (d : Dim) (L : ℕ) := Finset (V d L × Fin 2)

def doublons (X : Occupation d L) : Finset (V d L) :=
  Finset.univ.filter fun x => (x,0) ∈ X ∧ (x,1) ∈ X

def D (d : Dim) (L : ℕ) [NeZero L] : Op d L := ∑ x : V d L, doubleOp x

lemma double_apply (x : V d L) (ψ : Vec d L) (X : Occupation d L) :
    doubleOp x ψ X = if (x,0) ∈ X ∧ (x,1) ∈ X then ψ X else 0 := by
  unfold doubleOp
  rw [Module.End.mul_apply,create_annihilate_self_apply,create_annihilate_self_apply]
  split_ifs <;> simp_all

lemma D_apply (ψ : Vec d L) (X : Occupation d L) :
    D d L ψ X = ((doublons (d := d) X).card : ℂ) * ψ X := by
  rw [D,end_sum_apply]
  simp_rw [double_apply (d := d)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma D_projected {ψ : Vec d L} (hp : ψ ∈ projectedSpace (V d L)) : D d L ψ = 0 := by
  ext X
  rw [D_apply]
  by_cases hx : NoDouble X
  · have hempty : doublons (d := d) X = ∅ := by
      ext x
      simp [doublons, hx x]
    simp [hempty]
  · simp [hp X hx]

lemma count_sites (X : Occupation d L) : ∑ x : V d L, siteOcc X x = X.card := by
  have h : ∑ p : V d L × Fin 2, (if p ∈ X then (1 : ℂ) else 0) = X.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,mul_one]
    simp
  rw [Fintype.sum_prod_type] at h
  exact h

lemma defect_pair (x : V d L) (ψ : Vec d L) (X : Occupation d L) :
    ((siteNumber x - 1)^2 : Op d L) ψ X =
      2 * doubleOp x ψ X + (1 - siteOcc X x) * ψ X := by
  rw [onSite_apply, double_apply (d := d)]
  unfold siteOcc IsDefect
  rw [Fin.sum_univ_two]
  by_cases h0 : (x, (0 : Fin 2)) ∈ X <;> by_cases h1 : (x, (1 : Fin 2)) ∈ X <;>
    simp [h0,h1]
  ring

theorem centering (U : ℝ) {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) :
    hubbardOp (torusGraph d.toNat L) U ψ =
    hubbardModelOp (torusGraph d.toNat L) U ψ + ((U / 2 * (h : ℝ) : ℝ) : ℂ) • ψ := by
  have hn : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  ext X
  unfold hubbardOp hubbardModelOp
  simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul,end_sum_apply]
  simp_rw [defect_pair (d := d)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
    count_sites (d := d), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,hn]
  by_cases hX : X.card = torusSites d L - h
  · rw [hX,Nat.cast_sub hh]
    push_cast
    ring
  · rw [hp X hX]
    push_cast
    ring

lemma center_expect (U : ℝ) {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L}
    (hp : ψ ∈ sectorH d L h) (h1 : ‖ψ‖ = 1) :
    expect (hubbardOp (torusGraph d.toNat L) U) ψ =
    expect (hubbardModelOp (torusGraph d.toNat L) U) ψ + U / 2 * h := by
  unfold expect
  rw [centering U hh hp,inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,h1]
  simp

theorem raw_actual (U : ℝ) {h : ℕ} (hh : h ≤ torusSites d L) :
    rawH d L U h = groundEnergy (hubbardModelOp (torusGraph d.toNat L) U) (sectorH d L h) := by
  let G := torusGraph d.toNat L
  obtain ⟨χ,hχ,hne⟩ := projected_nonzero d L h
  have hs : ∃ ψ ∈ sectorH d L h, ψ ≠ 0 := ⟨χ,hχ.2,hne⟩
  obtain ⟨φ,hφ,h1,he⟩ := exists_groundVector (hubbardOp G U) _ hs
  obtain ⟨ψ,hψ,h2,hf⟩ := exists_groundVector (hubbardModelOp G U) _ hs
  have hv := variational (hubbardOp G U) hψ h2
  have hw := variational (hubbardModelOp G U) hφ h1
  change groundEnergy (hubbardOp G U) (sectorH d L h) - U/2*h =
    groundEnergy (hubbardModelOp G U) (sectorH d L h)
  linarith only [hv,hw,he,hf,center_expect U hh hφ h1,center_expect U hh hψ h2]

end FixedU
