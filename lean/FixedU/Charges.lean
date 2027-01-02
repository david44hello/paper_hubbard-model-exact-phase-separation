-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Sectors
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open scoped InnerProductSpace
open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

def Charge (j : ℕ) (ψ : Vec d L) : Prop :=
  ∀ X : Occupation d L, (doublons (d := d) X).card ≠ j → ψ X = 0

def level (X : Occupation d L) : Fin (torusSites d L + 1) :=
  ⟨(doublons (d := d) X).card, Nat.lt_succ_of_le (by
    simpa [V,Site,torusSites] using Finset.card_le_univ (doublons (d := d) X))⟩

def slice (ψ : Vec d L) (j : Fin (torusSites d L + 1)) : Vec d L :=
  WithLp.toLp 2 fun X => if level (d := d) X = j then ψ X else 0

theorem sum_slice (ψ : Vec d L) : ∑ j, slice (d := d) ψ j = ψ := by
  ext X
  simp [slice]

theorem charge_slice (ψ : Vec d L) (j : Fin (torusSites d L + 1)) :
    Charge (d := d) j (slice (d := d) ψ j) := by
  intro X hx
  have hne : level (d := d) X ≠ j := fun he => hx (congrArg Fin.val he)
  simp [slice,hne]

theorem sector_slice {h : ℕ} {ψ : Vec d L} (hp : ψ ∈ sectorH d L h)
    (j : Fin (torusSites d L + 1)) : slice (d := d) ψ j ∈ sectorH d L h := by
  intro X hx
  simp [slice,hp X hx]

lemma charge_eigen {j : ℕ} {ψ : Vec d L} (hc : Charge (d := d) j ψ) :
    D d L ψ = (j : ℂ) • ψ := by
  ext X
  rw [D_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases h : (doublons (d := d) X).card = j
  · rw [h]
  · rw [hc X h]; simp

theorem charge_preserved {W : Op d L} (hc : Commute (D d L) W) {j : ℕ} {ψ : Vec d L}
    (hp : Charge (d := d) j ψ) : Charge (d := d) j (W ψ) := by
  have he : D d L (W ψ) = (j : ℂ) • W ψ := by
    rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, charge_eigen hp, map_smul]
  intro X hx
  have h := congrArg (fun y : Vec d L => y X) he
  change D d L (W ψ) X = ((j : ℂ) • W ψ) X at h
  rw [D_apply, PiLp.smul_apply, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (fun h' => hx (Nat.cast_injective (R := ℂ) h'))

lemma charge_orth {i j : ℕ} (hij : i ≠ j) {ψ χ : Vec d L}
    (hψ : Charge (d := d) i ψ) (hχ : Charge (d := d) j χ) : ⟪ψ,χ⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun X _ => ?_
  by_cases h : (doublons (d := d) X).card = i
  · rw [hχ X (h ▸ hij)]
    simp
  · rw [hψ X h]
    simp

theorem sum_expect (W : Op d L) (hc : Commute (D d L) W) (ψ : Vec d L) :
    ∑ j, expect W (slice (d := d) ψ j) = expect W ψ := by
  have eq : ⟪ψ,W ψ⟫_ℂ = ∑ j, ⟪slice (d := d) ψ j, W (slice (d := d) ψ j)⟫_ℂ := by
    conv_lhs => rw [← sum_slice (d := d) ψ, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hne
      exact charge_orth (fun h => hne (Fin.ext h.symm)) (charge_slice ψ i)
        (charge_preserved hc (charge_slice ψ j))
    · simp
  simp only [expect, eq, Complex.re_sum]

lemma expect_one (ψ : Vec d L) : expect (1 : Op d L) ψ = ‖ψ‖^2 := by
  simp [expect,inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow]

lemma sum_mass_slice (ψ : Vec d L) : ∑ j, ‖slice (d := d) ψ j‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simpa only [expect_one (d := d)] using sum_expect (d := d) 1 (Commute.one_right _) ψ

lemma d_charge {j : ℕ} {ψ : Vec d L} (hc : Charge (d := d) j ψ) :
    expect (D d L) ψ = j * ‖ψ‖^2 := by
  rw [expect, charge_eigen hc, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

lemma d_nonneg (ψ : Vec d L) : 0 ≤ expect (D d L) ψ := by
  rw [← sum_expect _ (Commute.refl _) ψ]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [d_charge (charge_slice ψ j)]
  positivity

theorem charge_zero_projected {ψ : Vec d L} (hc : Charge (d := d) 0 ψ) :
    ψ ∈ projectedSpace (V d L) := by
  intro X hx
  apply hc
  intro he
  apply hx
  intro x h
  have hm : x ∈ doublons (d := d) X := by simpa [doublons] using h
  rw [Finset.card_eq_zero.mp he] at hm
  simp at hm

end FixedU
