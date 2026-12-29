-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarTile
public import ExactHubbard.PlanarCorner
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
open MeasureTheory WeakExchange.CellSurface WeakExchange.JointState
open SquareTJ SquareTJ.Statements2D GlueAverage GluePrice
open FixedU.Marginal
variable {L p p₁ q l l₁ kc n : ℕ} [NeZero L] [NeZero p] [NeZero p₁]
    {R w θ ς ζ τ η C₂ C c₀ a c b E F G m B : ℝ}
    {W : Window} {K : Cells .d2 L R w} {O : Region .d2 L}
    {f : Family (Fin n) L} {Q : Sites .d2 L}

open SquareTJ.PlanarZ

lemma price_per_corner (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (F : Sites .d2 L → Sites .d2 L → ℝ) {u : ℝ}
    (he : ∀ t Q, Q ∈ corners .d2 L q → F (t+Q) 0 = F t Q)
    (ht : ∀ t, (∑ Q ∈ corners .d2 L q, F t Q) ≤ u * vol .d2 R (Finset.univ : Region .d2 L))
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun t => F t Q) ≤ ((q:ℝ)/R)^2*u := by
  let π := Outside.unifSiteLaw .d2 L
  let X := corners .d2 L q
  have hc : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨Q,hQ⟩)
  have hm (z) (hz : z ∈ X) : π.mean (fun t => F t z) = π.mean (fun t => F t 0) := by
    unfold Law.mean
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight z) (fun t => π.weight t * F t 0))
    refine Finset.sum_congr rfl fun t _ => ?_
    change π.weight t * F t z = π.weight (t+z) * F (t+z) 0
    rw [he t z hz]
    rfl
  have h := π.mean_le (fun t _ => ht t)
  rw [Law.mean_sum,Law.mean_const,← card_corners_mul_s1_sq hr hq hd] at h
  rw [Finset.sum_congr rfl hm,Finset.sum_const,nsmul_eq_mul] at h
  rw [hm Q hQ]
  apply le_of_mul_le_mul_left _ hc
  exact h.trans_eq (by ring)

lemma mean_on_enlarged (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    (hk : K.k ∣ q) (ho : K.offset = 0)
    {g : Sites .d2 L → Family (Fin n) L} (hmove : ∀ t, Moves t f (g t))
    {u : ℝ} (hu : 0 ≤ u) (j : Bool)
    (ht : ∀ t, measureOn p l K τ η j (g t) Finset.univ ≤ u * vol .d2 R (Finset.univ : Region .d2 L))
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun t =>
      measureOn p l K τ η j (g t) (enlarged .d2 L q Q)) ≤ 9*((q:ℝ)/R)^2*u := by
  let X := Outside.enlargedCorners .d2 L q 1 Q
  let F := fun t z => measureOn p l K τ η j (g t) (cube q z)
  have hs : X ⊆ corners .d2 L q := Finset.filter_subset _ _
  have h1 (t z) (hz : z ∈ corners .d2 L q) : F (t+z) 0 = F t z := by
    have h := Moves.shift_corner hp hl hd K hk ho τ η
      ((hmove t).difference (hmove (t+z))) hz
    cases j
    · exact h.2
    · exact h.1
  have h2 (t) : (∑ z ∈ corners .d2 L q, F t z) ≤ u * vol .d2 R (Finset.univ : Region .d2 L) := by
    have h := measured_tile K hk ho hd (Finset.Subset.refl _) p l τ η j (g t)
    rw [corners_biUnion_cube hq] at h
    exact h.trans_le (ht t)
  have h3 (t) : measureOn p l K τ η j (g t) (enlarged .d2 L q Q) = ∑ z ∈ X, F t z := by
    have h := measured_tile K hk ho hd hs p l τ η j (g t)
    rw [show X.biUnion (cube q) = enlarged .d2 L q Q from Outside.enlargedRegion_one_eq Q] at h
    exact h.symm
  simp_rw [h3]
  rw [Law.mean_sum]
  refine (Finset.sum_le_sum fun z hz => price_per_corner hr hq hd F h1 h2 (hs hz)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  have hcard : (X.card:ℝ) ≤ 9 := by exact_mod_cast (show X.card ≤ 9 from Outside.enlargedCorners_card_le hq hd 1 hQ)
  gcongr

lemma mean_discrepancy (hr : 0 < R) (hq : 0 < q) (hd : q ∣ L)
    (hp : CellParams L p l) (hl : 2*l ≤ L)
    {g : Sites .d2 L → Family (Fin n) L} (hmove : ∀ t, Moves t f (g t))
    {u : ℝ} (ht : ∀ t, (∑ Q ∈ corners .d2 L q, familyExcess p l q W R (g t) Q) ≤
      u * vol .d2 R (Finset.univ : Region .d2 L))
    {Q : Sites .d2 L} (hQ : Q ∈ corners .d2 L q) :
    (Outside.unifSiteLaw .d2 L).mean (fun t => familyExcess p l q W R (g t) Q / ((q:ℝ)/R)^2) ≤ u := by
  let F := fun t => familyExcess p l q W R (g t)
  have h := price_per_corner hr hq hd F (fun t a ha =>
    ((hmove t).difference (hmove (t+a))).excess_eq hp hl hd W R ha) ht hQ
  simp only [show ∀ z : ℝ, z / ((q:ℝ)/R)^2 = (((q:ℝ)/R)^2)⁻¹ * z from fun z => div_eq_inv_mul ..,Law.mean_scale]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (((q:ℝ)/R)^2)⁻¹)).trans_eq ?_
  field_simp

end PlanarCost

end ExactHubbard.Coherent
