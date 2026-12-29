-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Physical
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardCoexistence.Phys FixedU.BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L]

lemma four_errors {N A B C D k j e r : ℝ} (hn : 1 ≤ N) (hr : 0 < r)
    (h₁ : |A-C| ≤ r) (h₂ : |B-D| ≤ r) (h₃ : |D/N + j| ≤ r)
    (h₄ : |(C + j*N + k) / N - e| ≤ r) :
    |(A-B+k)/N - e| < 5*r := by
  have hp : 0 < N := by linarith
  have hh : |(A-C)/N| ≤ r := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact h₁.trans (le_mul_of_one_le_right hr.le hn)
  have hk : |(B-D)/N| ≤ r := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact h₂.trans (le_mul_of_one_le_right hr.le hn)
  have hx : (A-B+k)/N - e =
      (A-C)/N - (B-D)/N - (D/N + j) + ((C + j*N + k)/N - e) := by
    field_simp
    ring
  rw [hx, abs_lt]
  rcases abs_le.mp hh with ⟨ha,hb⟩
  rcases abs_le.mp hk with ⟨hc,hd⟩
  rcases abs_le.mp h₃ with ⟨he,hf⟩
  rcases abs_le.mp h₄ with ⟨hg,hi⟩
  constructor <;> linarith

lemma rescale_error {N R V A e δ : ℝ} (hn : 0 < N) (hp : 0 < R) (hv : 0 < V)
    (he : |R ^ 2 * A / (N / V) - e| ≤ δ * (R ^ 2 * V)) :
    |A / N - e / (R ^ 2 * V)| ≤ δ := by
  rw [show A / N - e / (R ^ 2 * V) =
    (R ^ 2 * A / (N / V) - e) / (R ^ 2 * V) by field_simp]
  rwa [abs_div, abs_of_pos (show 0 < R ^ 2 * V by positivity),
    div_le_iff₀ (by positivity)]

/-- Recover the physical density and energy units. -/
def physicalEnergy (d : Dim) (U : ℝ) (E : ℝ → ℝ) (δ : ℝ) : ℝ :=
  E (δ * polaronR d U ^ d.toNat) / (polaronR d U ^ 2 * polaronR d U ^ d.toNat)

/-- The vanishing finite-torus operator error is taken at the same fixed
repulsion throughout both sector comparisons. -/
theorem transfer_limit {Z : Interaction d} {W : Probe d} {E : ℝ → ℝ} {U C a₀ : ℝ}
    {Y : Rotations d} (hp : 0 < U)
    (hc : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      RotationControl (d := d) (Y L) U C)
    (hr : Realizes Y W Z U) (he : Z.Limit U a₀ E) :
    HasLimit d (perturbedExcess W U) (physicalEnergy d U E) := by
  intro δ hδ A k hk hA hd
  let R := polaronR d U
  let V := R ^ d.toNat
  have hR : 0 < R := HubbardSurface.polaronR_pos d hp
  have hV : 0 < V := pow_pos hR _
  have hm : δ*V ∈ Set.Icc (-V) V :=
    ⟨(neg_nonpos.mpr hV.le).trans (mul_nonneg hδ.1 hV.le), mul_le_of_le_one_left hV.le hδ.2⟩
  rw [Metric.tendsto_nhds]
  intro ε heps
  let r := ε / 5
  have hrp : 0 < r := by unfold r; positivity
  obtain ⟨τ,ht,hb⟩ := he.2 (δ*V) hm (r * (R^2 * V)) (by positivity)
  have hz := hd.mul_const V
  rw [Metric.tendsto_nhds] at hz
  filter_upwards [hA.eventually hc, hA.eventually (hr r hrp),
      hA.eventually (he.1 r hrp), hA.eventually hb, hz τ ht] with n hc' hr' he' hb' hδ'
  have : NeZero (A n) := ⟨by have := (hk n).1.1; omega⟩
  have ht' := (hk n).1
  have hh := (hk n).2
  let N := torusSites d (A n)
  have hn : 0 < (N:ℝ) := torusSites_pos_real d
  have hn1 : 1 ≤ (N:ℝ) := by
    have hN : 0 < N := by exact_mod_cast hn
    exact_mod_cast hN
  have hsub : (N:ℝ) - ((N - k n : ℕ):ℝ) = k n := by rw [Nat.cast_sub hh]; ring
  have hnear : |((N:ℝ) - ((N - k n : ℕ):ℝ)) / volume d U (A n) - δ*V| < τ := by
    rw [hsub, show volume d U (A n) = (N:ℝ)/V from rfl, div_div_eq_mul_div,
        mul_div_right_comm]
    rw [Real.dist_eq] at hδ'
    exact hδ'
  have htarg := hb' ht' (N - k n) (by omega) hnear

  rw [hsub] at htarg
  have hw := perturbed_minimum (W := W) (Z := Z) (hc' ht') (hr' ht') hh
  have hw₀ := perturbed_minimum (W := W) (Z := Z) (hc' ht') (hr' ht') (Nat.zero_le _)
  rw [Nat.sub_zero] at hw₀
  rw [Real.dist_eq, perturbedExcess, dite_eq_right (NeZero.ne _),
    show ε = 5*r by unfold r; ring]
  exact four_errors hn1 hrp hw hw₀ (he' ht') (rescale_error hn hR hV htarg)

end ExactHubbard
