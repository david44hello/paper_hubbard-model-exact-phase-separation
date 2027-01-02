-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Moments
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open Blocks HubbardCoexistence.Phys
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J ε C₀ : ℝ}

lemma walk_change {ι : Type} {G : SimpleGraph ι} {f : ι → ℝ} {t : ℝ}
    (h : ∀ x y, G.Adj x y → |f x - f y| ≤ t) {x y : ι} (p : G.Walk x y) :
    |f x - f y| ≤ t * p.length := by
  induction p with
  | nil => simp
  | @cons x z y he w ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (h x z he) ih)

lemma gradient_of_edges {χ : V d L → ℝ} {t : ℝ} (r : ℕ) (ht : 0 ≤ t)
    (h : ∀ x y, (torusGraph d.toNat L).Adj x y → |χ x ^ 2 - χ y ^ 2| ≤ t) :
    CutoffGradient d χ r t := by
  intro S hs x hx y hy
  obtain ⟨p,hp⟩ := hs.2.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  have hl : p.length ≤ S.card := by simpa using hp.length_lt.le
  have hw := walk_change (f := fun z : ↥(S : Set (V d L)) => χ z.val ^ 2) (t := t)
    (fun a b hab => h a.val b.val hab) p
  exact hw.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) ht)

def totalPrice (Z : Perturbation d) (X : SetOfSites d L) (β : SetOfSites d L → ℝ) : ℝ :=
  ∑ S : SetOfSites d L, onorm (d := d) (Z.term S) * oscillation (d := d) S β X ^ 2

theorem price_unscaled (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    {χ : V d L → ℝ} {t A : ℝ} (ht0 : 0 ≤ t) (ha : 0 ≤ A)
    (hg : CutoffGradient d χ Z.range t) {X : SetOfSites d L} {α : ℝ → ℝ}
    (hl : WindowSlope α (blockCount χ X) (t * (Z.range : ℝ)^2) A)
    {H : SetOfSites d L} (hs : ∀ x ∉ H, χ x = 0) :
    totalPrice Z X (α ∘ blockCount χ) ≤ H.card * (momentFactor d C₀ ε * J) * (A*t)^2 := by
  have hnn : 0 ≤ momentFactor d C₀ ε := by unfold momentFactor shortFactor; positivity
  apply oscillation_price _ _ _ _ _ (fun _ => norm_nonneg _) (by positivity) (by positivity)
    (fun x _ => moment_four hA hL ht hj hc x)
  · intro S hS
    exact off_support χ α X S (fun x hx => hs x fun hm => Finset.disjoint_left.mp hS hx hm)
  · intro S hn
    have hn' : Z.term S ≠ 0 := fun h => hn (by simp [h])
    exact move_oscillation ht0 ha (term_range hA hL ht S hn') hg hl

/-- If no vacancy can move within a permitted support that meets
the cutoff, then the local price vanishes. -/
lemma no_hole_price (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (χ : V d L → ℝ) (α : ℝ → ℝ) (X : SetOfSites d L)
    (hfree : ∀ S : SetOfSites d L, Perturbation.Supported (d := d) Z.range S →
      (∃ x ∈ S, χ x ≠ 0) → Disjoint X S) :
    totalPrice Z X (α ∘ blockCount χ) = 0 := by
  unfold totalPrice
  apply Finset.sum_eq_zero
  intro S _
  by_cases hz : Z.term S = 0
  · simp [hz,onorm]
  by_cases hp : ∃ x ∈ S, χ x ≠ 0
  · have hempty := hfree S (term_range hA hL ht S hz) hp
    have he (T : SetOfSites d L) (h : holeKey (d := d) S T = holeKey (d := d) S X) : T = X := by
      obtain ⟨hk,hc⟩ := (same_key (d := d) S T X).mp h
      rw [Finset.disjoint_iff_inter_eq_empty.mp hempty,Finset.card_empty] at hc
      have hd := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hc)
      rwa [Finset.sdiff_eq_self_of_disjoint hd,Finset.sdiff_eq_self_of_disjoint hempty] at hk
    have hosc : oscillation (d := d) S (α ∘ blockCount χ) X = 0 := by
      refine le_antisymm (osc_le le_rfl ?_) (osc_nonneg _ _ _)
      intro T W ht hw
      rw [he T ht,he W hw,sub_self,abs_zero]
    rw [hosc]
    ring
  · push Not at hp
    rw [off_support χ α X S hp]
    ring

/-- Scale relation for the fixed-exchange conventions. -/
lemma scale_law (d : Dim) {J : ℝ} (hj : 0 < J) :
    polaronR d (4 / J)^2 * J * polaronR d (4 / J)^d.toNat = 1 := by
  have hR := HubbardSurface.polaronR_pos d (show 0 < 4/J by positivity)
  have hv := length_vol d hj
  rw [Real.rpow_neg hR.le,← dim_cast, Real.rpow_natCast] at hv
  have h : polaronR d (4/J)^2 * J = J ^ densExp d := by
    rw [length_sq d hj,inv_mul_eq_div,div_eq_iff (by positivity),mul_comm]
    exact (scale_product d hj).symm
  rw [h,← hv,inv_mul_cancel₀ (by positivity)]

theorem price_scale (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    {R ℓ s K A : ℝ} (hR : 0 < R) (hr : R = polaronR d (4/J))
    (hℓ : 0 < ℓ) (hS : 0 < s) (hk : 0 ≤ K) (ha : 0 ≤ A)
    {χ : V d L → ℝ}
    (hg : CutoffGradient d χ Z.range (K / (s*R*ℓ^d.toNat)))
    {X : SetOfSites d L} {α : ℝ → ℝ}
    (hl : WindowSlope α (blockCount χ X) (K / (s*ℓ^d.toNat)) A)
    {H : SetOfSites d L} {B : ℝ} (hb : 0 ≤ B) (hs : ∀ x ∉ H, χ x = 0)
    (hcard : (H.card : ℝ) ≤ B * (ℓ*R)^d.toNat) :
    R^2 * totalPrice Z X (α ∘ blockCount χ) ≤
      (B * momentFactor d C₀ ε) * (A*K)^2 / (R^2 * ℓ^d.toNat * s^2) := by
  have hm : 0 ≤ momentFactor d C₀ ε := by unfold momentFactor shortFactor; positivity
  have hrs : (Z.range : ℝ)^2 ≤ R := by
    rw [hr]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hA.1 2).trans_eq
      (Real.sq_sqrt (by rw [← hr]; exact hR.le))
  have heq : K / (s*R*ℓ^d.toNat) * (Z.range : ℝ)^2 ≤ K / (s*ℓ^d.toNat) := by
    field_simp
    exact mul_le_mul_of_nonneg_left hrs hk
  have hl' : WindowSlope α (blockCount χ X) (K/(s*R*ℓ^d.toNat) * (Z.range:ℝ)^2) A :=
    fun u v hu hv => hl u v (hu.trans heq) (hv.trans heq)
  have h := price_unscaled hA hL ht hj hc he (by positivity) ha hg hl' hs
  apply block_price_scale R J (B * momentFactor d C₀ ε) (A*K) ℓ s _ d.toNat
    hR hj hℓ hS (by positivity) (by rw [hr]; exact scale_law d hj)
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ momentFactor d C₀ ε * J))
    (sq_nonneg _)).trans_eq ?_
  ring

end FixedU
