-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Effective
public import FixedU.HPad
public import FixedU.Seam
public import FixedU.ChargeScale
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U : ℝ}

private lemma directed_torus_edge_bound (hL : 3 ≤ L) :
    (∑ x : V d L, ∑ y : V d L,
      if (torusGraph d.toNat L).Adj x y then (1 : ℝ) else 0) ≤
      2 * (d.toNat : ℝ) * (torusSites d L : ℝ) := by
  have hrow (x : V d L) :
      (∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y then (1 : ℝ) else 0) ≤
        2 * (d.toNat : ℝ) := by
    rw [Finset.sum_boole,torus_degree _ _ hL]
    push_cast
    exact le_rfl
  calc
    _ ≤ ∑ _x : V d L, (2 * (d.toNat : ℝ)) :=
      Finset.sum_le_sum fun x _ => hrow x
    _ = 2 * (d.toNat : ℝ) * (torusSites d L : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : Fintype.card (V d L) = torusSites d L := by
        simp [V, Site, torusSites]
      rw [hcard]
      ring

private lemma rawH_nonpos {h : ℕ} (hh : h ≤ torusSites d L) :
    rawH d L U h ≤ 0 := by
  rw [FixedU.raw_from_centered]
  have hV : (0 : ℝ) < (torusSites d L : ℝ) :=
    FixedU.torusSites_pos_real d
  have hb := FixedU.rawHub_le_endpoint d U hh
  have hm := mul_le_mul_of_nonneg_right hb hV.le
  have hdensity :
      holeDensity d L h * (torusSites d L : ℝ) = (h : ℝ) := by
    exact div_mul_cancel₀ _ hV.ne'
  rw [mul_assoc, hdensity] at hm
  linarith

private lemma expect_D_sum (ψ : Vec d L) :
    expect (D d L) ψ = ∑ x : V d L, expect (doubleOp x) ψ := by
  simp [D, expect, LinearMap.sum_apply, inner_sum]

private lemma expect_D_nonneg (ψ : Vec d L) :
    0 ≤ expect (D d L) ψ := by
  rw [FixedU.double_mean]
  exact Finset.sum_nonneg fun X _ =>
    mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma hopping_lower (hL : 3 ≤ L) {ψ : Vec d L}
    (hn : ‖ψ‖ = 1) :
    -(4 * (d.toNat : ℝ) * (torusSites d L : ℝ)) ≤
      expect (hoppingOp (torusGraph d.toNat L)) ψ := by
  have hb := HPad.abs_expect_hubbardModelOp_sub_le
    (⊥ : SimpleGraph (V d L)) (torusGraph d.toNat L)
    (by
      intro x y hxy
      cases hxy)
    (0 : ℝ) ψ
  have hz :
      expect (hoppingOp (⊥ : SimpleGraph (V d L))) ψ = 0 := by
    rw [HPad.expect_hoppingOp_eq]
    simp
  rw [HPad.expect_hubbardModelOp_eq,
    HPad.expect_hubbardModelOp_eq] at hb
  simp only [zero_mul, add_zero, hz, zero_sub, abs_neg,
    hn, one_pow, mul_one] at hb
  have hc :
      (∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧
          ¬ (⊥ : SimpleGraph (V d L)).Adj x y
        then (1 : ℝ) else 0) ≤
        2 * (d.toNat : ℝ) * (torusSites d L : ℝ) := by
    simpa using directed_torus_edge_bound (d := d) hL
  have hlower := (abs_le.mp hb).1
  nlinarith only [hlower, hc]

private lemma radius_power_le (hu : 0 < U) (hR : 1 ≤ polaronR d U) :
    polaronR d U ^ d.toNat ≤ U := by
  have hRpos : 0 < polaronR d U :=
    lt_of_lt_of_le zero_lt_one hR
  have hp : 0 ≤ polaronR d U ^ d.toNat :=
    (pow_pos hRpos _).le
  have hsquare : (1 : ℝ) ≤ polaronR d U ^ 2 := by
    nlinarith [sq_nonneg (polaronR d U - 1)]
  have hm := mul_nonneg (sub_nonneg.mpr hsquare) hp
  have hi := FixedU.radius_identity d hu
  nlinarith only [hm, hi, hu]

theorem raw_double (hu : 0 < U) (hR : 1 ≤ polaronR d U) (hL : 3 ≤ L)
    {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L} (hn : ‖ψ‖ = 1)
    (he : expect (hubbardModelOp (torusGraph d.toNat L) U) ψ ≤
      rawH d L U h + torusSites d L) :
    expect (D d L) ψ ≤ 16 * volume d U L := by
  have hV : (0 : ℝ) < (torusSites d L : ℝ) :=
    FixedU.torusSites_pos_real d
  have hraw : rawH d L U h ≤ 0 := rawH_nonpos hh
  have hhop := hopping_lower (d := d) hL hn
  have henergy := HPad.expect_hubbardModelOp_eq
    (torusGraph d.toNat L) U ψ
  rw [← expect_D_sum ψ] at henergy
  have hdim : (d.toNat : ℝ) ≤ 3 := by
    cases d <;> norm_num [Dim.toNat]
  have hdimV := mul_le_mul_of_nonneg_right hdim hV.le
  have hUD :
      U * expect (D d L) ψ ≤ 13 * (torusSites d L : ℝ) := by
    nlinarith only [he, hraw, hhop, henergy, hdimV]
  have hRpos : 0 < polaronR d U :=
    lt_of_lt_of_le zero_lt_one hR
  have hp : 0 < polaronR d U ^ d.toNat := pow_pos hRpos _
  have hpower := radius_power_le hu hR
  have hD0 := expect_D_nonneg ψ
  have hcomparison := mul_le_mul_of_nonneg_right hpower hD0
  change expect (D d L) ψ ≤
    16 * ((torusSites d L : ℝ) / polaronR d U ^ d.toNat)
  rw [← mul_div_assoc, le_div_iff₀ hp]
  nlinarith only [hcomparison, hUD, hV.le]

end ExactHubbard.Space
