-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MixConvex
public import ExactHubbard.Exact
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {Z : Interaction d} {U K : ℝ}

def raw (Z : Interaction d) (U : ℝ) (L n : ℕ) :=
  if _ : L = 0 then 0 else
    have : NeZero L := ⟨by assumption⟩
    Z.minimum U L n / torusSites d L

lemma raw_eq (Z : Interaction d) (U : ℝ) (L n : ℕ) [NeZero L] :
    raw Z U L n = Z.minimum U L n / torusSites d L := by
  simp only [raw,dite_eq_right (NeZero.ne L)]

def bulk (g : ℝ → ℝ) (U : ℝ) := -g 1 / exchangeJ U

def shifted (d : Dim) (U : ℝ) (g : ℝ → ℝ) (ρ : ℝ) :=
  polaronR d U ^ 2 * (polaronR d U ^ d.toNat *
    (g (1-ρ / polaronR d U ^ d.toNat) - g 1) + 2*d.toReal*ρ)

lemma bulk_eq (g : ℝ → ℝ) (hu : 0 < U) : bulk g U * exchangeJ U = -g 1 :=
  div_mul_cancel₀ _ (show 0 < exchangeJ U by unfold exchangeJ; positivity).ne'

lemma shifted_convex (d : Dim) (hu : 0 < U) {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Icc 0 2) g) : ConvexOn ℝ (domain d U) (shifted d U g) := by
  let V := polaronR d U ^ d.toNat
  have hp : 0 < V := pow_pos (HubbardSurface.polaronR_pos d hu) _
  have ht (x : ℝ) (hx : x ∈ domain d U) : 1-x/V ∈ Set.Icc (0:ℝ) 2 := by
    have h₁ : -1 ≤ x/V := (le_div_iff₀ hp).mpr (by simpa using hx.1)
    have h₂ : x/V ≤ 1 := (div_le_iff₀ hp).mpr (by simpa using hx.2)
    exact ⟨by linarith,by linarith⟩
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have h := hg.2 (ht x hx) (ht y hy) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [show a*(1-x/V)+b*(1-y/V) = 1-(a*x+b*y)/V by
    simp only [div_eq_mul_inv]; linear_combination hab] at h
  unfold shifted
  have h₁ := mul_le_mul_of_nonneg_left h hp.le
  have h₂ := congrArg (fun t : ℝ => V * t * g 1) hab
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (polaronR d U))
  have h₄ := congrArg (fun t : ℝ => polaronR d U ^ 2 * t) h₂
  dsimp only [V] at h₃ h₄
  linarith only [h₃,h₄]

lemma density_change {L : ℕ} [NeZero L] (hu : 0 < U) (n : ℕ) :
    1 - (((torusSites d L:ℝ)-n)/volume d U L) / polaronR d U ^ d.toNat = dens d L n := by
  have hp := torusSites_pos_real (L := L) d
  have hv := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  rw [volume,dens]
  field_simp
  ring

lemma scaled_identity {L : ℕ} [NeZero L] (hu : 0 < U) (Z : Interaction d) (n : ℕ)
    (g : ℝ → ℝ) (ρ : ℝ) :
    let v := volume d U L
    let h := (torusSites d L:ℝ) - n
    polaronR d U ^ 2 * (Z.minimum U L n + bulk g U * exchangeJ U * torusSites d L +
      2*d.toReal*h) / v - shifted d U g ρ =
    polaronR d U ^ 2 * polaronR d U ^ d.toNat *
      (raw Z U L n - g (1-ρ / polaronR d U ^ d.toNat)) +
      polaronR d U ^ 2 * (2*d.toReal) * (h/v-ρ) := by
  dsimp only
  have hp := torusSites_pos_real (L := L) d
  have hv := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  rw [bulk_eq g hu,raw_eq,volume,shifted]
  field_simp
  ring

end ExactHubbard.Full
