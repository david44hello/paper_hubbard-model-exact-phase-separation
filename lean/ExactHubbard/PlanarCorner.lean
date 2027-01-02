-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarCov
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]

def familyMean (p l : ℕ) [NeZero p] {n : ℕ} (f : Family (Fin n) L)
    (G : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ) :=
  (uniformLaw (PartDraw .d2 L p l)).mean fun P =>
    ∫ ω, mass P f ω * G P ω ∂allMeasure (Sites .d2 L) (CellIndex .d2 p)

set_option maxHeartbeats 2400000 in
lemma Moves.shift_corner {n : ℕ} {R w : ℝ} {p l q : ℕ} [NeZero p]
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (hL : q ∣ L)
    (K : Cells .d2 L R w) (hkq : K.k ∣ q) (hk0 : K.offset = 0)
    (τ η : ℝ) {Φ Ψ : Family (Fin n) L} {Q : Sites .d2 L} (h : Moves Q Φ Ψ) (hQ : Q ∈ corners .d2 L q) :
    familyMean p l Ψ (fun P ω =>
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (raw P Ψ ω) (cube q 0)) =
      familyMean p l Φ (fun P ω =>
        Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (raw P Φ ω) (cube q Q)) ∧
    familyMean p l Ψ (fun P ω =>
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
        (raw P Ψ ω) (cube q 0)) =
      familyMean p l Φ (fun P ω =>
        Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (raw P Φ ω) (cube q Q)) := by
  have hinside_shift : K.inside (cube q Q) = (K.inside (cube q 0)).image (· + Q) := by
    ext z
    simp only [Cells.inside, Cells.origins, hk0, add_zero, Finset.image_id',
      Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hz, hsub⟩
      have hnegQ : -Q ∈ corners .d2 L q := by
        simp only [corners, Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢
        intro j
        by_cases h0 : Q j = 0
        · simp [h0]
        · have hne : (Q j).val ≠ 0 := fun hv => h0 (by rw [← ZMod.natCast_zmod_val (Q j), hv]; simp)
          have hval : ((-Q) j).val = L - (Q j).val := by
            change (-Q j).val = _
            rw [ZMod.neg_val, ite_eq_right h0]
          rw [hval]
          exact Nat.dvd_sub hL (hQ j)
      refine ⟨z - Q, ⟨?_, ?_⟩, sub_add_cancel z Q⟩
      · simpa [sub_eq_add_neg] using mem_corners_add_of_dvd hkq hL hz hnegQ
      · intro x hx
        have hx' : x + Q ∈ K.box z := by
          have : x + Q ∈ (K.box (z - Q)).image (· + Q) := Finset.mem_image_of_mem _ hx
          rwa [Cells.box, cube_image_add, sub_add_cancel] at this
        have hxq : x + Q ∈ cube q Q := hsub hx'
        have : x + Q ∈ (cube q 0).image (· + Q) := by rwa [cube_image_add, zero_add]
        rcases Finset.mem_image.mp this with ⟨u, hu, huq⟩
        exact (add_right_cancel huq) ▸ hu
    · rintro ⟨u, ⟨hu, hsub⟩, rfl⟩
      refine ⟨mem_corners_add_of_dvd hkq hL hu hQ, ?_⟩
      intro x hx
      have hx' : x ∈ (K.box u).image (· + Q) := by rwa [Cells.box, cube_image_add]
      rcases Finset.mem_image.mp hx' with ⟨v, hv, rfl⟩
      have : v + Q ∈ (cube q 0).image (· + Q) := Finset.mem_image_of_mem _ (hsub hv)
      rwa [cube_image_add, zero_add] at this
  have hpt : ∀ (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L)),
      Outside.untruncEmptyVolume K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (raw P Ψ ω) (cube q 0) =
        Outside.untruncEmptyVolume K (2 * η)
          (partNoReadRegion τ (shiftPartDraw Q P) Finset.univ (shiftLabel Q ω))
          (raw (shiftPartDraw Q P) Φ (shiftLabel Q ω)) (cube q Q) ∧
      Outside.untruncBadCharge K (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (raw P Ψ ω) (cube q 0) =
        Outside.untruncBadCharge K (2 * η)
          (partNoReadRegion τ (shiftPartDraw Q P) Finset.univ (shiftLabel Q ω))
          (raw (shiftPartDraw Q P) Φ (shiftLabel Q ω)) (cube q Q) := by
    intro P ω
    let P' := shiftPartDraw Q P
    let ω' := shiftLabel Q ω
    have hΩ := partNoReadRegion_univ_translateWaveC τ Q P ω
    have hχ : ∀ x, (raw P Ψ ω).χ x =
        (raw P' Φ ω').χ (x + Q) :=
      fun x => partLabelSpinor_translateWaveC hp h2l Q P ω x
    have hΓ : ∀ x y i j, (raw P Ψ ω).Γ (x, i) (y, j) =
        (raw P' Φ ω').Γ (x + Q, i) (y + Q, j) := fun x y i j => by
      exact h.kernel_eq hp h2l P ω x y i j
    open Classical in
    constructor
    · unfold Outside.untruncEmptyVolume
      rw [hinside_shift, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hp_sh := untruncPredicates_shift_iff (R := R) (η := 2 * η) Q
        (partNoReadRegion τ P Finset.univ ω) (partNoReadRegion τ P' Finset.univ ω')
        (K.large z) (raw P Ψ ω)
        (raw P' Φ ω') hΩ hχ hΓ
      rw [cells_large_image_add] at hp_sh
      have hvol : vol .d2 R (K.box z) = vol .d2 R (K.box (z + Q)) := by
        unfold vol Cells.box
        rw [← cube_image_add, Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)]
      rw [hvol]
      by_cases he : Outside.untruncEmpty R (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (raw P Ψ ω) (K.large z)
      · rw [ite_eq_left he, ite_eq_left (hp_sh.2.1.mp he)]
      · rw [ite_eq_right he, ite_eq_right (mt hp_sh.2.1.mpr he)]
    · unfold Outside.untruncBadCharge
      rw [hinside_shift, Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hp_sh := untruncPredicates_shift_iff (R := R) (η := 2 * η) Q
        (partNoReadRegion τ P Finset.univ ω) (partNoReadRegion τ P' Finset.univ ω')
        (K.large z) (raw P Ψ ω)
        (raw P' Φ ω') hΩ hχ hΓ
      rw [cells_large_image_add] at hp_sh
      rw [hp_sh.2.2.2]
      by_cases hb : Outside.untruncBad R (2 * η) (partNoReadRegion τ P Finset.univ ω)
          (raw P Ψ ω) (K.large z)
      · rw [ite_eq_left hb, ite_eq_left (hp_sh.2.2.1.mp hb)]
      · rw [ite_eq_right hb, ite_eq_right (mt hp_sh.2.2.1.mpr hb)]
  have hstep : ∀ (G₁ G₂ : PartDraw .d2 L p l → (CellIndex .d2 p → Label (Sites .d2 L)) → ℝ),
      (∀ P ω, G₁ P ω = G₂ (shiftPartDraw Q P) (shiftLabel Q ω)) →
      familyMean p l Ψ G₁ = familyMean p l Φ G₂ := by
    intro G₁ G₂ hG
    unfold familyMean Law.mean
    refine Fintype.sum_equiv (shiftPartDraw Q) _ _ fun P => ?_
    have hw : (uniformLaw (PartDraw .d2 L p l)).weight P =
        (uniformLaw (PartDraw .d2 L p l)).weight (shiftPartDraw Q P) := rfl
    rw [hw]
    refine congrArg (_ * ·) ?_
    have hint : ∀ ω, mass P Ψ ω * G₁ P ω =
        (fun ω' => mass (shiftPartDraw Q P) Φ ω' *
          G₂ (shiftPartDraw Q P) ω') (shiftLabel Q ω) := fun ω => by
      rw [h.mass_eq hp h2l P ω, hG P ω]
    simp_rw [hint]
    exact (measurePreserving_shiftLabel Q).integral_comp'
      (f := shiftLabelMeas Q)
      (g := fun ω' => mass (shiftPartDraw Q P) Φ ω' *
        G₂ (shiftPartDraw Q P) ω')
  exact ⟨hstep _ _ (fun P ω => (hpt P ω).1), hstep _ _ (fun P ω => (hpt P ω).2)⟩


end PlanarCost

end ExactHubbard.Coherent
