-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.ExchangeCut
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace Spin
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J ε C₀ : ℝ} {ψ : Vec d L}

/-- Finite-volume local exchange bound. All bulk terms outside the region
cancel, even if a large number of its components are separated. -/
theorem exchange_finite (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hr : 1 ≤ Z.range)
    (A : SetOfSites d L) (hp : ψ ∈ projectedSpace (V d L))
    (hψ : Perturbation.noVacancy (d := d) A ψ) (hu : ‖ψ‖ = 1) :
    -(partValue A (terms Z J ψ)) ≤
      -Z.F J L 0 / torusSites d L * A.card +
      2 * surfaceCostZ d J ε * (edgeStrip (d := d) Z.range A).card := by
  let F := Z.F J L 0
  let W := partValue A (terms Z J ψ)
  let B := 2 * surfaceCostZ d J ε * (edgeStrip (d := d) Z.range A).card
  obtain ⟨φ,hf,hφ,hmin⟩ := exists_groundVector (Z.ham J L) _ (projected_nonzero d L 0)
  let e := share (terms Z J φ)
  have he : ∑ x, e x = F := by
    unfold e
    rw [share_all _ (terms_empty hA hL ht φ),sum_terms Z J hf]
    exact hmin
  have h (t : V d L) : F ≤ W + (∑ x ∈ Aᶜ, e (t + x)) + B := by
    obtain ⟨g,hg⟩ := Swap.gauge_exists (comapSign (shiftO (d := d) t) (stdSign _))
    have hv := cut_comparison hA hL ht hj hr A hp hψ hu (valid_pull t g hf)
      ((pull_norm hg φ).trans hφ)
    have hy (x : V d L) : share (terms Z J (pull (shiftO (d := d) t) g φ)) x = e (t+x) :=
      share_map (Equiv.addLeft t) (translate_terms hg Z J hf) x
    simp_rw [hy] at hv
    exact hv
  have hs := Finset.sum_le_sum (s := Finset.univ) fun t _ => h t
  have hei (x : V d L) : (∑ t, e (t+x)) = F := (Equiv.sum_comp (Equiv.addRight x) e).trans he
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_comm (s := Finset.univ) (t := Aᶜ)] at hs
  have hn : Fintype.card (V d L) = torusSites d L := by simp [V,Site,torusSites]
  simp only [hei,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.card_compl,
    hn] at hs
  rw [Nat.cast_sub (show A.card ≤ torusSites d L from hn ▸ Finset.card_le_univ A)] at hs
  have hpN : 0 < (torusSites d L : ℝ) := by
    have := NeZero.pos L
    unfold torusSites; positivity
  change -W ≤ -F / (torusSites d L : ℝ) * A.card + B
  apply le_of_mul_le_mul_left _ hpN
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hpN.ne']
  linarith only [hs]

/-- The internal bond sum counts both orientations. -/
def exchangeOn (A : SetOfSites d L) (ψ : Vec d L) :=
  (∑ x ∈ A, ∑ y ∈ A, if (torusGraph d.toNat L).Adj x y then expect (singletOp x y) ψ else 0) / 2

def localZ (Z : Perturbation d) (A : SetOfSites d L) (ψ : Vec d L) :=
  ∑ S ∈ A.powerset, expect (Z.term S) ψ

lemma part_formula (Z : Perturbation d) (A : SetOfSites d L) (J : ℝ) (ψ : Vec d L) :
    partValue A (terms Z J ψ) = localZ Z A ψ - J * exchangeOn (d := d) A ψ := by
  have hp : Finset.univ.filter (fun S => S ⊆ A) = A.powerset := by ext; simp
  unfold partValue terms localZ exchangeOn
  rw [← Finset.sum_filter,hp,Finset.sum_add_distrib]
  have he : (∑ S ∈ A.powerset, ∑ x : V d L, ∑ y : V d L,
      if ({x,y} : SetOfSites d L) = S then bond J ψ x y else 0) =
      ∑ x ∈ A, ∑ y ∈ A, bond J ψ x y := by
    rw [Finset.sum_comm]
    have hrow (x : V d L) :
        (∑ S ∈ A.powerset, ∑ y : V d L, if ({x,y} : SetOfSites d L) = S then bond J ψ x y else 0) =
        if x ∈ A then ∑ y ∈ A, bond J ψ x y else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq,Finset.mem_powerset,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      by_cases hx : x ∈ A
      · simp [hx]
      · simp [hx]
    simp_rw [hrow]
    simp
  rw [he]
  unfold bond
  simp only [← mul_ite_zero,← Finset.mul_sum]
  ring

/-- The undoped thermodynamic normalization appearing in Lemma 3.2. -/
def ExchangeLimit (Z : Perturbation d) (J aZ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    |(-Z.F J L 0 / torusSites d L) / J - aZ| ≤ η

theorem exchangeZ (hA : Z.Admissible J C₀ ε) (hj : 0 < J) (hr : 1 ≤ Z.range)
    {aZ : ℝ} (ha : ExchangeLimit Z J aZ) (η : ℝ) (hη : 0 < η) :
    let R := polaronR d (4/J)
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → ∀ A : SetOfSites d L,
    ∀ ψ ∈ projectedSpace (V d L), Perturbation.noVacancy (d := d) A ψ → ‖ψ‖ = 1 →
    R^(-d.toReal) * exchangeOn (d := d) A ψ - R^2 * localZ Z A ψ ≤
      aZ * (R^(-d.toReal) * A.card) +
      2 * (ε + (2*d.toNat : ℕ) * 13) * R^(-d.toReal) * (edgeStrip (d := d) Z.range A).card +
      η * (R^(-d.toReal) * torusSites d L) := by
  let R := polaronR d (4/J)
  have he : R^(-d.toReal) = R^2 * J := by
    unfold R
    rw [length_sq d hj,length_vol d hj,inv_mul_eq_div,eq_div_iff (by positivity),mul_comm]
    exact scale_product d hj
  filter_upwards [ha η hη,eventually_gt_atTop (2 * Z.range)] with L hl hL
  intro inst ht A ψ hp hψ h1
  have hv := exchange_finite hA hL ht hj hr A hp hψ h1
  rw [part_formula] at hv
  have hlim := (abs_le.mp (hl ht)).2
  rw [sub_le_iff_le_add,div_le_iff₀ hj] at hlim
  have hc : (A.card:ℝ) ≤ torusSites d L := by
    exact_mod_cast (show A.card ≤ torusSites d L by simpa [V,Site,torusSites] using Finset.card_le_univ A)
  have h0 := mul_le_mul_of_nonneg_right hlim (Nat.cast_nonneg (α := ℝ) A.card)
  have h2 := mul_le_mul_of_nonneg_left hc (mul_pos hη hj).le
  have h3 : J * exchangeOn (d := d) A ψ - localZ Z A ψ ≤ aZ * J * A.card +
      2 * (ε + (2*d.toNat : ℕ) * 13) * J * (edgeStrip (d := d) Z.range A).card +
      η * J * torusSites d L := by
    unfold surfaceCostZ bondLimit at hv
    linarith only [hv,h0,h2]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg R)]
end Spin

end FixedU
