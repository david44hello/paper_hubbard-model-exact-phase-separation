-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Witness
public import ExactHubbard.Balance
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L]

theorem critical_eventually (d : Dim) :
    ∀ᶠ U : ℝ in atTop, critical d U ∈ Set.Ioc (0:ℝ) 1 := by
  have hr := HubbardSurface.Sec1.rhoStarConst_pos d
  filter_upwards [eventually_gt_atTop (0:ℝ),
    small_exchange.eventually (density_small d hr)] with U hu hδ
  have hj : 0 < exchangeJ U := div_pos (by norm_num) hu
  have hx := length_vol d hj
  rw [show 4 / exchangeJ U = U from exchange_of_inverse U] at hx
  rw [critical, hx]
  exact ⟨by positivity, hδ.2⟩

/-- The zero interaction is included in every perturbation budget.
Identifying both thermodynamic limits requires the exact sector shift. -/
theorem exact_of_stability (st : StabilityLaw d) : ExactLaw d := by
  intro ν hn hn'
  obtain ⟨U₀, ε, hu₀, he, h⟩ := st ν hn hn' 1 le_rfl
  filter_upwards [eventually_ge_atTop U₀, critical_eventually d] with U hu hc
  have hp := hu₀.trans_le hu
  obtain ⟨e, ht, m, p, hs⟩ :=
    h U hu (unperturbed d) (allowed_unperturbed d _ (div_nonneg he.le hp.le))
  have hl : HasLimit d (hubExcess d U) e := by
    intro δ hδ A k hk hA hd
    apply (ht δ hδ A k hk hA hd).congr
    exact fun n => by
      have : NeZero (A n) := ⟨by have := (hk n).1.1; omega⟩
      exact unperturbed_eq d U (A n) (k n) (hk n).2
  refine ⟨thermoH d U hp, m, p, fun δ hδ => ?_⟩
  have h1 : δ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(mul_pos hn hc.1).le.trans hδ.1,
      hδ.2.trans ((mul_le_of_le_one_left hc.1.le (by linarith)).trans hc.2)⟩
  exact (limit_identification hl δ h1).trans (hs δ hδ)

/-- A unitary conjugation error in operator norm bounds the difference
of ground energies, uniformly in every physical charge sector. -/
theorem sector_error {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} {U C δ : ℝ}
    (hc : RotationControl (d := d) Y U C) {A B : Op d L}
    (hr : onorm (d := d) (conjugate Y A - B) ≤ δ)
    {h : ℕ} (_hh : h ≤ torusSites d L) :
    |groundEnergy A (sectorH d L h) - groundEnergy B (sectorH d L h)| ≤ δ := by
  have test (ψ : Vec d L) (hn : ‖ψ‖ = 1) :
      |expect A ψ - expect B (Y ψ)| ≤ δ := by
    have h₁ := bilin_cost (d := d) (conjugate Y A - B) (Y ψ) (Y ψ)
    have heq : conjugate Y A (Y ψ) = Y (A ψ) := by
      change Y (A (Y.symm (Y ψ))) = Y (A ψ)
      rw [Y.symm_apply_apply]
    rw [LinearMap.sub_apply, heq, inner_sub_right, Y.inner_map_map, Complex.sub_re,
        Y.norm_map, hn, one_mul, mul_one] at h₁
    exact h₁.trans hr
  obtain ⟨χ, hχ, hn⟩ := projected_nonzero d L h
  have hs : ∃ ψ ∈ sectorH d L h, ψ ≠ 0 := ⟨χ, hχ.2, hn⟩
  obtain ⟨x,hx,h1,he⟩ := exists_groundVector A _ hs
  obtain ⟨y,hy,h2,hf⟩ := exists_groundVector B _ hs
  have mem (z : Vec d L) : Y z ∈ sectorH d L h ↔ z ∈ sectorH d L h := hc.1 _ z
  have hm : Y.symm y ∈ sectorH d L h := (mem _).mp (by rwa [Y.apply_symm_apply])
  have hn' : ‖Y.symm y‖ = 1 := (Y.symm.norm_map _).trans h2
  have hx' := variational B ((mem _).mpr hx) ((Y.norm_map _).trans h1)
  have hy' := variational A hm hn'
  have hu := (abs_le.mp (test _ hn')).2
  rw [Y.apply_symm_apply] at hu
  exact abs_le.mpr ⟨by linarith only [hx', he, (abs_le.mp (test x h1)).1],
    by linarith only [hy', hf, hu]⟩

theorem perturbed_minimum {Y : Vec d L ≃ₗᵢ[ℂ] Vec d L} {U C δ : ℝ}
    {Z : Interaction d} {W : Probe d} (hc : RotationControl (d := d) Y U C)
    (hr : onorm (d := d) (conjugate Y
      (hubbardModelOp (torusGraph d.toNat L) U + total (terms W L)) - Z.ham U L) ≤ δ)
    {h : ℕ} (hh : h ≤ torusSites d L) :
    |perturbedE W U L h - Z.minimum U L (torusSites d L - h)| ≤ δ :=
  sector_error hc hr hh

end ExactHubbard
