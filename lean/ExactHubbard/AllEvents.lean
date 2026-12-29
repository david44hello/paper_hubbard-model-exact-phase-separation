-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Translated
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open FixedU.Spin
variable {ν U t : ℝ} {P : Setup d ν} {W : Plan P U} {L : ℕ} [NeZero L]

/-- A bound on each translation of a nonempty set of origins gives a
bound with identical average over the entire torus. -/
lemma origin_mean (O : SetOfSites d L) (ho : O.Nonempty) (f : V d L → ℝ)
    {ε : ℝ} (h : ∀ r, ∑ z ∈ O, f (r+z) ≤ O.card * ε) :
    ∑ z, f z ≤ torusSites d L * ε := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun r _ => h r
  rw [Finset.sum_comm,Finset.sum_const,sites_card,nsmul_eq_mul] at hh
  have he (z : V d L) : (∑ r, f (r+z)) = ∑ r, f r :=
    Equiv.sum_comp (Equiv.addRight z) f
  simp_rw [he,Finset.sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Finset.card_pos.mpr ho) : (0:ℝ) < O.card)
  linarith only [hh]

theorem Scale.all_events (T : Scale W t) {ε : ℝ} (hcost : ∀ ℓ ≥ t,
    3^d.toNat * 4 * Layout.fixedLoss P.D ℓ * ℓ^d.toNat ≤ ε * P.weight) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → T.Q ∣ L →
      ∀ n : ℕ, ∀ ψ : Vec d L, ψ ∈ electronSector (V d L × Fin 2) n → ‖ψ‖ = 1 →
      T.nearMin ψ → ∑ z, T.Events ψ z ≤ torusSites d L * ε := by
  filter_upwards [T.compatible_events hcost] with L h
  intro inst hl hd n ψ hn hψ hm
  apply origin_mean (corners d L T.Q)
    ⟨_,cornerOf_mem_corners T.Q (0 : V d L)⟩ (T.Events ψ)
  intro r
  obtain ⟨g,hg⟩ := Swap.gauge_exists (comapSign (shiftO (d := d) r) (stdSign _))
  have hs : shiftSigns (d := d) r g := hg
  have h₁ := (pull_norm hs ψ).trans hψ
  have h₂ : T.nearMin (pull (shiftO (d := d) r) g ψ) := by
    rw [Scale.nearMin,translate_grand W.Z W.pos _ _ ((by decide : 3 ≤ 4).trans hl.1) hs hn hψ]
    exact hm
  have h₃ := h hl hd _ h₁ h₂
  simp_rw [translate_events T hs ψ] at h₃
  exact h₃

end ExactHubbard.Space
