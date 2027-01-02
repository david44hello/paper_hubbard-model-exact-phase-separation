-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ScaleLimit
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {Z : Interaction d} {U K : ℝ}

lemma error_transfer {A : ℝ} (ha : 0 < A) (V K B ρ : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ x y : ℝ, |x-ρ| < τ →
      |y| ≤ ε + modCost K (1-x/V) (1-ρ/V) → |A*y + B*(x-ρ)| ≤ δ := by
  let e (x : ℝ) := A * modCost K (1-x/V) (1-ρ/V) + |B*(x-ρ)|
  have he : Continuous e := by unfold e modCost; fun_prop
  have hz : e ρ = 0 := by simp [e,mod_vanish]
  have hδ : 0 < δ/2 := by positivity
  obtain ⟨τ,ht,hh⟩ := Metric.continuousAt_iff.mp (he.continuousAt (x := ρ)) _ hδ
  refine ⟨δ/2/A,by positivity,τ,ht,?_⟩
  intro x y hx hy
  have h := hh (show dist x ρ < τ by rwa [Real.dist_eq])
  rw [Real.dist_eq,hz,sub_zero] at h
  have hv := mul_le_mul_of_nonneg_left hy ha.le
  rw [mul_add,mul_div_cancel₀ _ ha.ne'] at hv
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos ha]
  have hm := (le_abs_self (e x)).trans h.le
  unfold e at hm
  linarith only [hv,hm]

theorem Mix.bulk_limit (H : Mix d K (raw Z U)) (hu : 0 < U) :
    Z.Bulk U (bulk (envelope d K (raw Z U)) U) := by
  intro δ hd
  filter_upwards [H.uniform 1 hd] with L h
  intro inst he
  have h₁ := h he (torusSites d L) (by omega)
  have hn : dens d L (torusSites d L) = 1 := div_self (torusSites_pos_real d).ne'
  rw [hn,mod_vanish,add_zero,raw_eq] at h₁
  rw [bulk_eq _ hu,← sub_eq_add_neg]
  exact h₁

theorem Mix.energy_limit (H : Mix d K (raw Z U)) (hu : 0 < U) :
    ∃ a₀ E, Z.Limit U a₀ E ∧ ConvexOn ℝ (domain d U) E := by
  let g := envelope d K (raw Z U)
  refine ⟨bulk g U,shifted d U g,⟨H.bulk_limit hu,?_⟩,shifted_convex d hu H.convex⟩
  intro ρ _ δ hd
  have hv := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hr := pow_pos (HubbardSurface.polaronR_pos d hu) 2
  obtain ⟨ε,hε,τ,ht,hw⟩ := error_transfer (mul_pos hr hv) (polaronR d U ^ d.toNat)
    K (polaronR d U ^ 2 * (2*d.toReal)) ρ hd
  refine ⟨τ,ht,?_⟩
  filter_upwards [H.uniform (1-ρ / polaronR d U ^ d.toNat) hε] with L h
  intro inst hL n hn
  dsimp only
  intro hx
  rw [scaled_identity hu Z n g ρ]
  apply hw _ _ hx
  rw [density_change hu]
  exact h hL n hn

end ExactHubbard.Full
