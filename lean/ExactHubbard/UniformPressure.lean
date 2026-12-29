-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.UniformLine
public import ExactHubbard.Few
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {Z : Interaction d} {a₀ U μ ρ δ : ℝ} {e : ℝ → ℝ}

def Above (Z : Interaction d) (a₀ U μ p : ℝ) (L : ℕ) (x : ℝ) :=
  ∀ [NeZero L], IsEvenTorusSize L → ∀ n ≤ 2 * torusSites d L,
    ((torusSites d L:ℝ)-n)/volume d U L = x →
    polaronR d U ^ 2 * (Z.minimum U L n + a₀*exchangeJ U*torusSites d L +
      2*d.toReal*((torusSites d L:ℝ)-n)) / volume d U L ≥ μ*x-p

theorem uniform_above (hlim : Z.Limit U a₀ e) (hs : supportLine (domain d U) e ρ μ)
    (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ x ∈ domain d U, Above Z a₀ U μ (μ*ρ-e ρ+δ) L x := by
  apply Space.uniform_on
  intro x hx
  obtain ⟨τ,hτ,h⟩ := hlim.2 x hx _ (half_pos hδ)
  have hc : ContinuousAt (fun y : ℝ => μ*y) x := by fun_prop
  obtain ⟨σ,hσ,hsmall⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hδ)
  refine ⟨min τ σ,lt_min hτ hσ,?_⟩
  filter_upwards [h] with L hl
  intro y hy inst he n hn hny
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy
  have h₃ := hsmall (x := y) (by rw [Real.dist_eq]; exact h₂)
  rw [Real.dist_eq] at h₃
  have h₄ := hl he n hn
  dsimp only at h₄
  rw [hny] at h₄
  linarith only [(abs_le.mp (h₄ h₁)).1,(abs_lt.mp h₃).2,hs.2 x hx]

lemma density_mem (d : Dim) (hu : 0 < U) {L n : ℕ} [NeZero L]
    (hn : n ≤ 2*torusSites d L) :
    ((torusSites d L:ℝ)-n)/volume d U L ∈ domain d U := by
  have hp := pow_pos (polaronR_pos d hu) d.toNat
  have hv : 0 < volume d U L := div_pos (torusSites_pos_real d) hp
  have hc : (n:ℝ) ≤ 2*torusSites d L := by exact_mod_cast hn
  have heq : polaronR d U ^ d.toNat * volume d U L = torusSites d L :=
    mul_div_cancel₀ _ hp.ne'
  exact ⟨(le_div_iff₀ hv).mpr (by rw [neg_mul,heq]; linarith only [hc]),
    (div_le_iff₀ hv).mpr (by rw [heq]; exact sub_le_self _ (Nat.cast_nonneg _))⟩

theorem sector_floor (hu : 0 < U) (hlim : Z.Limit U a₀ e)
    (hs : supportLine (domain d U) e ρ μ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ n ≤ 2 * torusSites d L, ∀ ψ : Vec d L,
      ψ ∈ electronSector (V d L × Fin 2) n → ‖ψ‖ = 1 →
      -(μ*ρ-e ρ+δ) * volume d U L ≤ grand Z U a₀ μ Finset.univ 0 ψ := by
  filter_upwards [uniform_above hlim hs hδ] with L hl
  intro inst he n hn ψ hψ h1
  have hv : 0 < volume d U L := div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hu) _)
  have h := (le_div_iff₀ hv).mp (hl _ (density_mem d hu hn) he n hn rfl)
  rw [sub_mul,mul_assoc μ,div_mul_cancel₀ _ hv.ne'] at h
  have ha : Z.minimum U L n ≤ expect (Z.ham U L) ψ := variational (Z.ham U L) hψ h1
  rw [grand_sector Z hu _ _ ((by decide : 3 ≤ 4).trans he.1) hψ h1]
  linarith only [h,mul_le_mul_of_nonneg_left ha (sq_nonneg (polaronR d U))]

end ExactHubbard.Leaf
