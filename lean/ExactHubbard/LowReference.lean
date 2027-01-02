-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.UniformPressure
public import ExactHubbard.ContactTrial
public import ExactHubbard.SlopeControl
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {Z : Interaction d} {a₀ U μ ρ δ b ε : ℝ} {e : ℝ → ℝ}

def Reference (Z : Interaction d) (U a₀ μ ρ δ p : ℝ) (L : ℕ) [NeZero L] :=
  ∃ pL : ℝ, Lowest Z U a₀ μ L pL ∧ pL ≤ p + δ ∧
    ∃ φ : Ensemble d L, φ.energy Z U a₀ μ Finset.univ 0 ≤ (-pL+δ)*volume d U L ∧
      φ.avg (localVacancies Finset.univ) / volume d U L ≤ 2*ρ

def Pure {L : ℕ} [NeZero L] (ψ : Vec d L) (hn : ‖ψ‖ = 1) : Ensemble d L :=
  ⟨1,fun _ => ψ,by simp [hn]⟩

theorem low_reference (hu : 4 ≤ U) (hR : 1 ≤ polaronR d U)
    (hlim : Z.Limit U a₀ e) (hs : supportLine (domain d U) e ρ μ)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hsmall : δ ≤ ρ/2)
    (hc : ∀ L : ℕ, ∀ [NeZero L],
      cost (d := d) U ε (fun _ => 1) (Finset.univ : SetOfSites d L) ≤ ρ/2 * volume d U L)
    (hf : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ p : ℝ, Lowest Z U a₀ μ L p →
      ∀ ψ : Vec d L, ‖ψ‖ = 1 →
      -p * volume d U L - cost (d := d) U ε (fun _ => 1) (Finset.univ : SetOfSites d L) ≤
        grand Z U a₀ μ Finset.univ (fun _ => 1) ψ)
    (hpress : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ ψ : Vec d L, ‖ψ‖ = 1 →
      -(μ*ρ-e ρ+δ/2) * volume d U L ≤ grand Z U a₀ μ Finset.univ 0 ψ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      Reference Z U a₀ μ ρ δ (μ*ρ-e ρ) L := by
  have hp : 0 < U := by linarith
  filter_upwards [trial hp hlim hs hρ (half_pos hδ),hf,hpress] with L ht h₁ h₂
  intro inst he
  obtain ⟨p,hpL,φ,hφ,hg⟩ := Low.exists_lowest d Z hp a₀ μ L
  have hv : 0 < volume d U L := div_pos (torusSites_pos_real d) (pow_pos (polaronR_pos d hp) _)
  have hpp : p ≤ μ*ρ-e ρ+δ/2 := by
    apply le_of_mul_le_mul_right _ hv
    linarith only [h₂ he φ hφ,hg]
  obtain ⟨h,hh,hk,ψ,hψ,hn,hen⟩ := ht he
  have ha : grand Z U a₀ μ Finset.univ 0 ψ ≤ (-p+δ)*volume d U L := by
    linarith only [hen,mul_le_mul_of_nonneg_right hpp hv.le]
  have hd := defect_bound hR ε (h₁ he p hpL ψ hn) (hc L) ha hsmall
  refine ⟨p,hpL,by linarith only [hpp,hδ],Pure (d := d) ψ hn,?_,?_⟩
  · change (∑ _ : Fin 1, grand Z U a₀ μ Finset.univ 0 ψ) ≤ _
    rwa [Fin.sum_univ_one]
  · change (∑ _ : Fin 1, expect (E d L) ψ) / volume d U L ≤ _
    rw [Fin.sum_univ_one,balance hh hψ hn,div_le_iff₀ hv]
    linarith only [hk,hd]

end ExactHubbard.Leaf
