-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NearTilt
public import ExactHubbard.CollarPrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U ε b c S : ℝ} {M : ℕ} (G : Layout d L)

/-- Uniform in the depth and the rounding of the base side. -/
lemma small_extra (d : Dim) (M : ℕ) (S : ℝ) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ U : ℝ in atTop,
      exchangeJ U ^ 2 * (collarFactor d M * (S+1)^d.toNat) ≤ c * b ^ ((d.toReal-1)/d.toReal) := by
  have hj := (tendsto_nhdsWithin_iff.mp small_exchange).1
  have ht := (hj.pow 2).mul_const (collarFactor d M * (S+1)^d.toNat)
  rw [zero_pow two_ne_zero,zero_mul] at ht
  exact ht.eventually (ge_mem_nhds (show (0:ℝ) < c * b ^ ((d.toReal-1)/d.toReal) by positivity))

lemma price_of_raise (hu : 0 < U) (he : ε ∈ Set.Icc (0:ℝ) 1) (hM : 1 ≤ G.M)
    (hs : G.scale U 0 ≤ S+1) (hs' : 1 ≤ G.scale U 0)
    (hsm : exchangeJ U ^ 2 * (collarFactor d G.M * (S+1)^d.toNat) ≤
      c * b ^ ((d.toReal-1)/d.toReal))
    (s : G.Record) (κ : V d L → ℝ) {ψ : Vec d L} (hn : ‖ψ‖ = 1) :
    cost (d := d) U ε (raise (d := d) U (G.nearSites s) κ) Finset.univ ≤
      cost (d := d) U ε κ Finset.univ + interface d b (G.scale U 0) c * G.payment U s ψ := by
  rw [raise_cost hu]
  have hpay : 0 ≤ G.payment U s ψ := Finset.sum_nonneg fun X _ =>
    mul_nonneg (sq_nonneg _) (G.pay_nonneg U s X _)
  have hfactor : 0 ≤ collarFactor d G.M := by unfold collarFactor; positivity
  have hp := G.positive_scale hu 0
  have hvol := G.volume_price hu s hM hn
  have h₁ : 0 ≤ regionVol (d := d) U (G.nearSites s) :=
    div_nonneg (Nat.cast_nonneg _) (pow_pos (polaronR_pos d hu) _).le
  have h₂ : ε^2 * exchangeJ U^2 / 2 ≤ exchangeJ U^2 := by
    linarith only [sq_nonneg (exchangeJ U),
      mul_le_of_le_one_left (sq_nonneg (exchangeJ U)) (pow_le_one₀ (n := 2) he.1 he.2)]
  have h₃ : 0 ≤ c * b ^ ((d.toReal-1)/d.toReal) :=
    (mul_nonneg (sq_nonneg _) (mul_nonneg hfactor
      (pow_pos (hp.trans_le hs) _).le)).trans hsm
  refine add_le_add_right ?_ _
  calc
    _ ≤ exchangeJ U ^ 2 * (collarFactor d G.M * G.scale U 0 ^ d.toNat * G.payment U s ψ) :=
      mul_le_mul h₂ hvol h₁ (sq_nonneg _)
    _ ≤ exchangeJ U ^ 2 * (collarFactor d G.M * (S+1)^d.toNat * G.payment U s ψ) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hsm.trans (le_mul_of_one_le_right h₃ (one_le_pow₀ hs'))) hpay

end ExactHubbard.Layout
