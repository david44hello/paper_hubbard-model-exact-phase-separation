-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Exact
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Centered charge with a smooth profile, still counting a doublon as
minus one, even after the rotation. -/
def smooth (χ : V d L → ℝ) (u : ℝ) (X : Occupation d L) : ℝ :=
  (∑ x, χ x * missing (d := d) {x} X) - u

/-- Widen the sharp interval in the original state, then transfer its
smooth version through the unitary. No bound on the number of doublons
in the rotated state enters this step. -/
lemma smooth_transfer (ψ : Vec d L) (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L)
    (χ : V d L → ℝ) (ν ℓ : ℝ) (q : ℕ) (z : V d L) (u r s δ : ℝ)
    (hr : 0 ≤ r) (hs : 0 < s) (hd : 0 ≤ δ)
    (hl : u-r ≤ ν * (rhoStarConst d * ℓ^d.toNat))
    (hu : (1-ν) * (rhoStarConst d * ℓ^d.toNat) ≤ u+r) (hn : ‖ψ‖ = 1)
    (hc : ∀ y : Vec d L, ‖Y.symm (diagOp (smooth (d := d) χ u) y) -
      diagOp (smooth (d := d) χ u) (Y.symm y)‖ ≤ δ * ‖y‖) :
    middle (d := d) (pureOp ψ) ν ν ℓ q z ≤
      2 * eventMass (Y ψ) (smooth (d := d) χ u) (r+s+s) +
      2 * (δ/s)^2 + countMean ψ (centered (d := d) q z u) (smooth (d := d) χ u) / s := by
  let a := centered (d := d) q z u
  let b := smooth (d := d) χ u
  have h₁ : middle (d := d) (pureOp ψ) ν ν ℓ q z ≤ eventMass ψ a r := by
    unfold middle eventMass
    dsimp only
    refine Finset.sum_le_sum fun X _ => ?_
    rw [pure_prob]
    split
    · rename_i hm
      have he : |a X| ≤ r := by
        unfold a centered
        rw [abs_le]
        constructor <;> linarith [hm.1,hm.2]
      rw [ite_eq_left he]
    · split <;> [exact sq_nonneg _; exact le_rfl]
  have h₂ := window_transfer Y.symm.toContinuousLinearEquiv.toContinuousLinearMap b
    (add_nonneg hr hs.le) (show r+s < r+s+s by linarith) hd
    (fun y => (Y.symm.norm_map y).le) hc (Y ψ)
  change eventMass (Y.symm (Y ψ)) b (r+s) ≤
    2 * eventMass (Y ψ) b (r+s+s) + 2 * (δ/(r+s+s-(r+s)) * ‖Y ψ‖)^2 at h₂
  rw [Y.symm_apply_apply, Y.norm_map, hn, mul_one, add_sub_cancel_left] at h₂
  exact (h₁.trans (widen ψ a b r s hs)).trans (add_le_add_left h₂ _)

/-- Estimates still needed at a fixed physical cube side. The error budget
is split between the transformed distribution, the commutator and the
boundary layer. The profiles and rotation are common to the charge sectors. -/
def SmoothAt (d : Dim) (L : ℕ) [NeZero L] (U ν ε ℓ : ℝ) (q : ℕ) : Prop :=
  ∃ (Y : Vec d L ≃ₗᵢ[ℂ] Vec d L) (χ : V d L → V d L → ℝ) (u r s δ : ℝ),
  (∀ z x, χ z x ∈ Set.Icc (0:ℝ) 1) ∧ 0 ≤ r ∧ 0 < s ∧ 0 ≤ δ ∧
  u-r ≤ ν*(rhoStarConst d * ℓ^d.toNat) ∧ (1-ν)*(rhoStarConst d * ℓ^d.toNat) ≤ u+r ∧
  (δ/s)^2 ≤ ε/8 ∧
  (∀ z, ∀ y : Vec d L, ‖Y.symm (diagOp (smooth (d := d) (χ z) u) y) -
     diagOp (smooth (d := d) (χ z) u) (Y.symm y)‖ ≤ δ * ‖y‖) ∧
  ∀ h ≤ torusSites d L, holeDensity d L h ∈ Band d U ν →
  ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
    (sectorH d L h) ψ →
  (∑ z, eventMass (Y ψ) (smooth (d := d) (χ z) u) (r+s+s)) ≤
    (Fintype.card (V d L):ℝ) * (ε/8) ∧
  (∑ z, countMean ψ (centered (d := d) q z u) (smooth (d := d) (χ z) u)) ≤
    (Fintype.card (V d L):ℝ) * (ε/2) * s

/-- Average over origins after taking the spectral mixture. A separate
choice of translation for each eigenvector would not suffice. -/
lemma mixed_bound {U ν ε ℓ : ℝ} {q h : ℕ} {ρ : Op d L}
    (hr : IsHubbardGround d L U h ρ)
    (hp : ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ →
      ∑ x : V d L, middle (d := d) (pureOp ψ) ν ν ℓ q x ≤
        (Fintype.card (V d L):ℝ) * ε)
    (O : SetOfSites d L) (hO : O.Nonempty) :
    ∃ z : V d L, fraction (d := d) ρ ν ν ℓ q O z ≤ ε := by
  obtain ⟨n,w,φ,hw,hs,hφ,rfl⟩ := ground_state_mixture _ _ ρ hr
  apply translate_fraction _ _ _ _ _ _ hO
  simp_rw [middle_mixture (d := d)]
  rw [Finset.sum_comm]
  have hm := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hp (φ i) (hφ i)) (hw i))
  rw [← Finset.sum_mul, hs, one_mul] at hm
  simpa only [← Finset.mul_sum] using hm

theorem translate_of_smooth {U ν ε ℓ : ℝ} {q h : ℕ} {ρ : Op d L}
    (H : SmoothAt d L U ν ε ℓ q) (hh : h ≤ torusSites d L) (hd : holeDensity d L h ∈ Band d U ν)
    (hg : IsHubbardGround d L U h ρ) (O : SetOfSites d L) (hO : O.Nonempty) :
    ∃ z : V d L, fraction (d := d) ρ ν ν ℓ q O z ≤ ε := by
  obtain ⟨Y,χ,u,r,s,δ,_,hr,hs,hδ,hl,hu,he,hc,h⟩ := H
  apply mixed_bound hg _ O hO
  intro ψ hψ
  obtain ⟨h₁,h₂⟩ := h _ hh hd ψ hψ
  have ha (z : V d L) := smooth_transfer (d := d) ψ Y (χ z) ν ℓ q z u r s δ
    hr hs hδ hl hu hψ.2.1 (hc z)
  have hb := Finset.sum_le_sum (s := Finset.univ) fun z _ => ha z
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hb
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card (V d L))
  linarith only [hb,h₁,(div_le_iff₀ hs).mpr h₂,mul_le_mul_of_nonneg_left he hn]

def SmoothScales (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1/2 → ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ U ≥ U₀, ∀ t ≥ t₀, ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧ ℓ * polaronR d U = q ∧
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ≤ L → SmoothAt d L U ν ε ℓ q

theorem space_of_smooth (h : SmoothScales d) : SpatialLaw d := by
  intro ν hn hn'
  obtain ⟨U₀,hu,h₀⟩ := h ν hn hn'
  refine ⟨U₀,hu,fun ε he => ?_⟩
  obtain ⟨t₀,ht,h₁⟩ := h₀ ε he
  refine ⟨t₀,ht,fun U hU t hT => ?_⟩
  obtain ⟨ℓ,hℓ,q,hq,hR,hL⟩ := h₁ U hU t hT
  refine ⟨ℓ,hℓ,q,hq,hR,?_⟩
  filter_upwards [hL] with L h
  intro inst hsize hqL k hk hd ρ hg O ho
  exact translate_of_smooth (h hsize hqL) hk hd hg O ho.1

theorem spatial_conclusion (h : ∀ d : Dim, SmoothScales d) : theorem_1_3 :=
  fun d => space_of_smooth (h d)

end ExactHubbard
