-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnBase
import all HubbardPlane.Limit.Defs
import all HubbardPlane.Body.Defs
import all HubbardPlane.Body.TorForm
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

namespace HubbardPlane

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardTexture (TorMom)
open scoped Matrix

open Classical in
/-- `⟨v, A v⟩` with the matrix `A` of equation (A.10): `A = α + (θ / 2) (P + P')` if `‖P - P'‖ ≤ δ`, and `A = 1` otherwise. -/
def formXYAt (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℝ :=
  if projDist P P' ≤ δ ^ 2 then turn * sq2 v + transverse / 2 * (sq2 (P *ᵥ v) + sq2 (P' *ᵥ v)) else sq2 v

end HubbardPlane

namespace HubbardPlane

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardDoping.Spin HubbardDoping.Body
open scoped ComplexConjugate Matrix

variable {L : ℕ} [NeZero L]

/-- `𝒬_{s,a}[F]` on the torus, for the projections `|χ(x)⟩⟨χ(x)|`. -/
def torQAt (δ : ℝ) (χ F : T2 L → Fin 2 → ℂ) (a : Fin 2) (s : ℕ) : ℝ :=
  1 / (s : ℝ) ^ 2 * ∑ x, formXYAt δ (chiP (χ x)) (chiP (χ (x + Pi.single a (s : ZMod L)))) (F (x + Pi.single a (s : ZMod L)) - F x)

/-- `𝒬̄[F] = ∑_a ∫ 𝒬_{s,a}[F] dν(s)` on the torus. -/
def torQbarAt (δ : ℝ) (n₀ s₀ : ℕ) (χ F : T2 L → Fin 2 → ℂ) : ℝ := ∑ a, scaleAvg n₀ s₀ (torQAt δ χ F a)

end HubbardPlane

namespace HubbardPlane

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open HubbardDoping.Spin (ip)
open scoped ComplexConjugate Matrix

/-- `A` lies between `α` and `1`. -/
theorem formXY_boundsAt (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u : Fin 2 → ℂ) :
    turn * sq2 u ≤ formXYAt δ (chiP χ) (chiP χ') u ∧ formXYAt δ (chiP χ) (chiP χ') u ≤ sq2 u := by
  unfold formXYAt
  have hu : 0 ≤ sq2 u := sq2_nonneg u
  have h1 : 0 ≤ sq2 (chiP χ *ᵥ u) := sq2_nonneg _
  have h2 : 0 ≤ sq2 (chiP χ' *ᵥ u) := sq2_nonneg _
  have h3 : sq2 (chiP χ *ᵥ u) ≤ sq2 u := sq2_chiP_le h u
  have h4 : sq2 (chiP χ' *ᵥ u) ≤ sq2 u := sq2_chiP_le h' u
  have h4' := mul_le_mul_of_nonneg_left (add_le_add h3 h4) transverse_nn
  have h5 := mul_nonneg transverse_nn (add_nonneg h1 h2)
  have h6 := mul_le_mul_of_nonneg_right turn_one hu
  unfold transverse at *
  split_ifs <;> constructor <;> linarith

lemma formXY_nonnegAt (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u : Fin 2 → ℂ) :
    0 ≤ formXYAt δ (chiP χ) (chiP χ') u :=
  (mul_nonneg (turn_nn) (sq2_nonneg u)).trans (formXY_boundsAt δ h h' u).1

/-- The change of `u` by `w`. -/
theorem formXY_add_leAt (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u w : Fin 2 → ℂ) {t : ℝ} (ht : 0 < t) :
    formXYAt δ (chiP χ) (chiP χ') (u + w) ≤ (1 + t) * formXYAt δ (chiP χ) (chiP χ') u + (1 + 1 / t) * formXYAt δ (chiP χ) (chiP χ') w := by
  by_cases hc : projDist (chiP χ) (chiP χ') ≤ δ ^ 2
  · simp only [formXYAt, if_pos hc, Matrix.mulVec_add]
    have h0 := mul_le_mul_of_nonneg_left (sq2_add_le_t u w ht) (turn_nn : 0 ≤ turn)
    have h1 := mul_le_mul_of_nonneg_left (sq2_add_le_t (chiP χ *ᵥ u) (chiP χ *ᵥ w) ht) (by exact div_nonneg transverse_nn zero_le_two : 0 ≤ transverse / 2)
    have h2 := mul_le_mul_of_nonneg_left (sq2_add_le_t (chiP χ' *ᵥ u) (chiP χ' *ᵥ w) ht) (by exact div_nonneg transverse_nn zero_le_two : 0 ≤ transverse / 2)
    calc turn * sq2 (u + w) + transverse / 2 * (sq2 (chiP χ *ᵥ u + chiP χ *ᵥ w) + sq2 (chiP χ' *ᵥ u + chiP χ' *ᵥ w))
        ≤ turn * ((1 + t) * sq2 u + (1 + 1 / t) * sq2 w) +
          (transverse / 2 * ((1 + t) * sq2 (chiP χ *ᵥ u) + (1 + 1 / t) * sq2 (chiP χ *ᵥ w)) +
           transverse / 2 * ((1 + t) * sq2 (chiP χ' *ᵥ u) + (1 + 1 / t) * sq2 (chiP χ' *ᵥ w))) := by
          rw [mul_add]
          exact add_le_add h0 (add_le_add h1 h2)
      _ = (1 + t) * (turn * sq2 u + transverse / 2 * (sq2 (chiP χ *ᵥ u) + sq2 (chiP χ' *ᵥ u))) +
          (1 + 1 / t) * (turn * sq2 w + transverse / 2 * (sq2 (chiP χ *ᵥ w) + sq2 (chiP χ' *ᵥ w))) := by ring
  · simp only [formXYAt, ite_eq_right hc]
    exact sq2_add_le_t u w ht

variable {L : ℕ} [NeZero L]

theorem torQ_nonnegAt (δ : ℝ) (χ F : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) (s : ℕ) : 0 ≤ torQAt δ χ F a s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => formXY_nonnegAt δ (hχ x) (hχ _) _)

lemma torQ_add_leAt (δ : ℝ) (χ F R : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) (s : ℕ)
    {t : ℝ} (ht : 0 < t) :
    torQAt δ χ (fun x => F x + R x) a s ≤
      (1 + t) * torQAt δ χ F a s + (1 + 1 / t) * (4 / (s : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold torQAt
  generalize (Pi.single a (s : ZMod L) : T2 L) = S
  have h1 : ∀ x, formXYAt δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + t) * formXYAt δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) - F x) +
        (1 + 1 / t) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
    intro x
    have e : F (x + S) + R (x + S) - (F x + R x) = (F (x + S) - F x) + (R (x + S) - R x) := by abel
    rw [e]
    refine (formXY_add_leAt δ (hχ x) (hχ (x + S)) _ _ ht).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left ((formXY_boundsAt δ (hχ x) (hχ (x + S)) _).2.trans (sq2_sub_le _ _)) (by positivity)
  have h2 : ∑ x, formXYAt δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + t) * ∑ x, formXYAt δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) - F x) +
        (1 + 1 / t) * (4 * ∑ x, sq2 (R x)) := by
    have h3 := shift_sum S fun x => sq2 (R x)
    have h4 : (1 + 1 / t) * (4 * ∑ x, sq2 (R x)) = ∑ x, (1 + 1 / t) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
      ring
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => h1 x
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

lemma avg_add_leAt (δ : ℝ) (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T2 L → Fin 2 → ℂ)
    (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) {t : ℝ} (ht : 0 < t) :
    scaleAvg n₀ s₀ (torQAt δ χ (fun x => F x + R x) a) ≤
      (1 + t) * scaleAvg n₀ s₀ (torQAt δ χ F a) + (1 + 1 / t) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  rw [← scaleAvg_affine n₀ s₀ hn hs]
  refine scaleAvg_mono n₀ s₀ fun s h _ => (torQ_add_leAt δ χ F R hχ a s ht).trans (add_le_add le_rfl ?_)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast h
  have h2 : 4 / (s : ℝ) ^ 2 ≤ 4 / (s₀ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs0.le h1 2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Finset.sum_nonneg fun x _ => sq2_nonneg _)

end HubbardPlane
