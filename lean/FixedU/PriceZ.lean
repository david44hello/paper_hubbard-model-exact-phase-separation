-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Price
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

variable {d : Dim} {L : ℕ} [NeZero L] {Z : Perturbation d} {J ε C₀ : ℝ}

omit [NeZero L] in
lemma supported_distance {r : ℕ} {S : SetOfSites d L}
    (hs : Perturbation.Supported (d := d) r S) {x y : V d L} (hx : x ∈ S) (hy : y ∈ S) :
    (torusGraph d.toNat L).dist x y ≤ r := by
  let G := torusGraph d.toNat L
  let i : SimpleGraph.Hom (G.induce (S : Set (V d L))) G :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  obtain ⟨p,hp⟩ := hs.2.exists_isPath ⟨x,hx⟩ ⟨y,hy⟩
  have hl : p.length ≤ S.card := by simpa using hp.length_lt.le
  exact (SimpleGraph.dist_le (p.map i)).trans (by rw [SimpleGraph.Walk.length_map]; exact hl.trans hs.1)

/-- The last assertion of Lemma 3.4, including operable sets of more
than three sites in the tail of the potential. -/
theorem price_zero (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (χ : V d L → ℝ) (α : ℝ → ℝ) (X : SetOfSites d L)
    (hfree : ∀ x ∈ X, ∀ y, χ y ≠ 0 → Z.range < (torusGraph d.toNat L).dist x y) :
    totalPrice Z X (α ∘ blockCount χ) = 0 := by
  apply no_hole_price hA hL ht
  rintro S hs ⟨y,hy,hχ⟩
  exact Finset.disjoint_left.mpr fun x hx hm =>
    (not_lt.mpr (supported_distance hs hm hy)) (hfree x hx y hχ)

/-- A single estimate for counts and normalized counts. The derivative
bound is used in its interval Lipschitz form, including endpoints. -/
theorem normalized_price (hA : Z.Admissible J C₀ ε) (hL : 2 * Z.range < L)
    (ht : IsEvenTorusSize L) (hj : 0 < J) (hc : 0 ≤ C₀) (he : 0 ≤ ε)
    {R ℓ s K A N : ℝ} (hR : 0 < R) (hr : R = polaronR d (4/J))
    (hℓ : 0 < ℓ) (hs : 0 < s) (hk : 0 ≤ K) (ha : 0 ≤ A) (hn : 0 < N)
    {χ : V d L → ℝ}
    (hg : ∀ x y, (torusGraph d.toNat L).Adj x y → |χ x ^ 2 - χ y ^ 2| ≤ K / (s * R))
    {X : SetOfSites d L} {α : ℝ → ℝ}
    (hl : WindowSlope α (blockCount χ X / N) (K / (s*N)) A)
    {H : SetOfSites d L} {B : ℝ} (_hb : 0 ≤ B) (hsub : ∀ x ∉ H, χ x = 0)
    (hcard : (H.card : ℝ) ≤ B * (ℓ*R)^d.toNat) :
    R^2 * totalPrice Z X (fun T => α (blockCount χ T / N)) ≤
      B * momentFactor d C₀ ε * (A*K)^2 * ℓ^d.toNat / (R^2 * s^2 * N^2) := by
  have hm : 0 ≤ momentFactor d C₀ ε := by unfold momentFactor shortFactor; positivity
  have hrs : (Z.range : ℝ)^2 ≤ R := by
    rw [hr]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hA.1 2).trans_eq
      (Real.sq_sqrt (by rw [← hr]; exact hR.le))
  have heq : K / (s*R) * (Z.range:ℝ)^2 ≤ K / s := by
    field_simp
    exact mul_le_mul_of_nonneg_left hrs hk
  have hwin (v : ℝ) (hv : |v - blockCount χ X| ≤ K / (s*R) * (Z.range:ℝ)^2) :
      |v/N - blockCount χ X/N| ≤ K/(s*N) := by
    rw [← sub_div,abs_div,abs_of_pos hn]
    exact (div_le_div_of_nonneg_right (hv.trans heq) hn.le).trans_eq (by ring)
  have hslope : WindowSlope (fun v => α (v/N)) (blockCount χ X)
      (K/(s*R) * (Z.range:ℝ)^2) (A/N) := by
    intro v z hv hz
    have h := hl _ _ (hwin _ hv) (hwin _ hz)
    rw [← sub_div,abs_div,abs_of_pos hn] at h
    exact h.trans_eq (by ring)
  have bound := price_unscaled hA hL ht hj hc he (by positivity) (div_nonneg ha hn.le)
    (gradient_of_edges Z.range (by positivity) hg) hslope hsub
  have hsc : R^2*J*R^d.toNat = 1 := by rw [hr]; exact scale_law d hj
  refine (mul_le_mul_of_nonneg_left bound (sq_nonneg R)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ momentFactor d C₀ ε * J))
    (sq_nonneg _)) (sq_nonneg R)).trans_eq ?_
  rw [mul_pow ℓ R]
  calc
    _ = (B * momentFactor d C₀ ε * (A*K)^2 * ℓ^d.toNat / (R^2 * s^2 * N^2)) *
        (R^2*J*R^d.toNat) := by field_simp
    _ = _ := by rw [hsc,mul_one]

end FixedU
