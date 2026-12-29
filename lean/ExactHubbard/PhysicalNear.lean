-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.UniformLine
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U t : ℝ} {P : Setup d ν} {W : Plan P U} {L : ℕ} [NeZero L]

lemma near_sector {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} {C η : ℝ} {A B : Op d L}
    (hc : RotationControl (d := d) Y U C) (hr : onorm (d := d) (conjugate Y A - B) ≤ η)
    {h : ℕ} (hh : h ≤ torusSites d L) {ψ : Vec d L} (hn : ‖ψ‖ = 1)
    (he : expect A ψ ≤ groundEnergy A (sectorH d L h) + η * torusSites d L) (hp : 0 < η) :
    expect B (Y ψ) ≤ groundEnergy B (sectorH d L h) + 3 * η * torusSites d L := by
  have h₁ := bilin_cost (d := d) (conjugate Y A - B) (Y ψ) (Y ψ)
  have heq : conjugate Y A (Y ψ) = Y (A ψ) := by
    change Y (A (Y.symm (Y ψ))) = Y (A ψ)
    rw [Y.symm_apply_apply]
  rw [LinearMap.sub_apply,heq,inner_sub_right,Y.inner_map_map,Complex.sub_re,Y.norm_map,
    hn,one_mul,mul_one] at h₁
  have h₂ : |expect A ψ - expect B (Y ψ)| ≤ η := h₁.trans hr
  have h₃ := sector_error hc hr hh
  have hN : 1 ≤ (torusSites d L:ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt
      (Nat.cast_pos (α := ℝ) |>.mp (torusSites_pos_real d (L := L)))))
  linarith only [he,(abs_le.mp h₂).1,(abs_le.mp h₃).2,le_mul_of_one_le_right hp.le hN]

lemma near_units {r v a b m p h δ η N : ℝ} (hr : 0 < r) (hv : 0 < v)
    (hn : 0 < N) (he : r^2 * a / (N/v) ≤ m*(h/(N/v))-p+δ/2)
    (hc : b ≤ a + 3*η*N) (ht : η ≤ δ / (6*r^2*v)) :
    r^2*b - m*h + p*(N/v) ≤ δ*(N/v) := by
  have h₁ := (div_le_iff₀ (div_pos hn hv)).mp he
  rw [add_mul,sub_mul,mul_assoc m,div_mul_cancel₀ _ (div_pos hn hv).ne'] at h₁
  have h₂ : r^2*(3*η*N) ≤ δ/2*(N/v) := by
    rw [← mul_div_assoc,le_div_iff₀ hv]
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp ht) hn.le]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hc (sq_nonneg r)]

/-- The tolerance may depend on the scale, which is fixed before the size
of the torus. It allows the extra energy of a seam in a padded torus. -/
theorem Scale.physical_near (T : Scale W t) :
    ∃ η ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ h ≤ torusSites d L, (h:ℝ) / volume d U L ∈ Set.Icc (lower d P.b) (upper d P.b) →
      ∀ ψ : Vec d L, ψ ∈ sectorH d L h → ‖ψ‖ = 1 →
      expect (hubbardModelOp (torusGraph d.toNat L) U) ψ ≤ rawH d L U h + η * torusSites d L →
      W.Y L ψ ∈ sectorH d L h ∧ T.nearMin (W.Y L ψ) := by
  have hr := polaronR_pos d W.pos
  let η := min 1 (T.error / (6 * polaronR d U ^ 2 * polaronR d U ^ d.toNat))
  have hp : 0 < η := lt_min zero_lt_one (div_pos T.error_pos (by positivity))
  refine ⟨η,⟨hp,min_le_left _ _⟩,?_⟩
  filter_upwards [W.control,W.realizes η hp,W.uniform (half_pos T.error_pos)]
    with L hY hreal hline
  intro inst he h hh hd ψ hψ hn henergy
  have hc := hY he
  have hmem : W.Y L ψ ∈ electronSector (V d L × Fin 2) (torusSites d L-h) :=
    (hc.1 _ _).mpr hψ
  refine ⟨hmem,?_⟩
  have hop := hreal he
  simp only [total,no_terms,Finset.sum_const_zero,add_zero] at hop
  rw [raw_actual U hh] at henergy
  have h₁ := near_sector hc hop hh hn henergy hp
  have h₂ := hline _ hd he h hh rfl
  have hsub : (torusSites d L:ℝ) - ((torusSites d L-h:ℕ):ℝ) = h := by
    rw [Nat.cast_sub hh]; ring
  rw [nearMin,grand_sector W.Z W.pos _ _ ((by decide : 3 ≤ 4).trans he.1) hmem
    ((W.Y L).norm_map _ |>.trans hn),hsub]
  refine near_units (η := η) hr (pow_pos hr d.toNat) (torusSites_pos_real d) h₂ ?_
    (min_le_right _ _)
  change expect (W.Z.ham U L) (W.Y L ψ) ≤
    W.Z.minimum U L (torusSites d L-h) + 3*η*torusSites d L at h₁
  linarith only [h₁]

end ExactHubbard.Space
