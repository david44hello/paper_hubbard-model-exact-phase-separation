-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Model
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

private lemma even_sign (z : ℤ) : (-1 : ℂ) ^ (2*z) = 1 := by
  rw [zpow_mul]
  norm_num

/-- The ordering sign multiplied by the correction depends on the second
interior only through its signed charge, even when that charge is negative. -/
theorem corrected_sign (q : ℤ) (h d : ℕ) :
    (-1 : ℂ) ^ (q * (h : ℤ)) * (-1 : ℂ) ^ (q * (d : ℤ)) =
      (-1 : ℂ) ^ (q * ((h : ℤ) - d)) := by
  have heq : q * (h:ℤ) + q * (d:ℤ) = q * ((h:ℤ)-d) + 2 * (q*(d:ℤ)) := by ring
  rw [← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0), heq,
    zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0), even_sign, mul_one]

/-- Any charge preserving matrix element on the second interior survives
conjugation by this corrected sign, including pair creation or removal. -/
theorem corrected_marginal {ι : Type} (q : ℤ) (h d : ι → ℕ) (A : ι → ι → ℂ)
    (hA : ∀ i j, (h i : ℤ) - d i ≠ (h j : ℤ) - d j → A i j = 0)
    (i j : ι) :
    let σ := fun k => (-1 : ℂ) ^ (q * (h k : ℤ)) * (-1 : ℂ) ^ (q * (d k : ℤ))
    star (σ i) * A i j * σ j = A i j := by
  dsimp only
  rw [corrected_sign, corrected_sign]
  by_cases hx : (h i:ℤ)-d i = (h j:ℤ)-d j
  · rw [hx, mul_right_comm, star_zpow₀, star_neg, star_one,
        ← zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0), ← two_mul, even_sign, one_mul]
  · simp [hA i j hx]

end ExactHubbard
