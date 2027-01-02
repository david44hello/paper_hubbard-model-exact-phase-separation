-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.SpatialMean
public import FixedU.Window
public import HubbardCoexistence.Phys.MixedStates
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L]

/-- Probability of an occupation configuration in a rank-one state. -/
theorem pure_prob {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Fock ι) (S : Finset ι) :
    basisProb (pureOp φ) S = ‖φ S‖ ^ 2 := by
  unfold basisProb
  change (⟪EuclideanSpace.single S (1 : ℂ),
      ⟪φ, EuclideanSpace.single S (1 : ℂ)⟫_ℂ • φ⟫_ℂ).re = ‖φ S‖ ^ 2
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one, one_mul, one_mul, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma basis_mixture {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (w : Fin n → ℝ)
    (φ : Fin n → Fock ι) (S : Finset ι) :
    basisProb (∑ i, (w i : ℂ) • pureOp (φ i)) S = ∑ i, w i * basisProb (pureOp (φ i)) S := by
  simp only [basisProb, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    inner_smul_right, Complex.re_sum, Complex.re_ofReal_mul]

theorem middle_mixture {n : ℕ} (w : Fin n → ℝ) (φ : Fin n → Vec d L) (ν ε ℓ : ℝ)
    (q : ℕ) (z : V d L) :
    middle (d := d) (∑ i, (w i : ℂ) • pureOp (φ i)) ν ε ℓ q z =
      ∑ i, w i * middle (d := d) (pureOp (φ i)) ν ε ℓ q z := by
  unfold middle
  dsimp only
  simp_rw [basis_mixture, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  split <;> simp

/-- No choice of a common eigenvector for all translations is required. -/
theorem mixed_translate {U ν ε ℓ : ℝ} {q h : ℕ} {ρ : Op d L}
    (hr : IsHubbardGround d L U h ρ)
    (hp : ∀ ψ : Vec d L, IsGroundVector (hubbardModelOp (torusGraph d.toNat L) U)
      (sectorH d L h) ψ →
      ∑ x : V d L, middle (d := d) (pureOp ψ) ν ε ℓ q x ≤
        (Fintype.card (V d L) : ℝ) * ε)
    (O : SetOfSites d L) (hO : O.Nonempty) :
    ∃ z : V d L, fraction (d := d) ρ ν ε ℓ q O z ≤ ε := by
  obtain ⟨n,w,φ,hw,hs,hφ,rfl⟩ := ground_state_mixture _ _ ρ hr
  apply translate_fraction _ _ _ _ _ _ hO
  simp_rw [middle_mixture (d := d)]
  rw [Finset.sum_comm]
  have hm := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hp (φ i) (hφ i)) (hw i))
  simp only [← Finset.sum_mul, hs, one_mul] at hm
  simpa only [← Finset.mul_sum] using hm

/-- Signed charge in a cube, relative to an interval center. -/
def centered (q : ℕ) (z : V d L) (u : ℝ) (X : Finset (V d L × Fin 2)) :=
  missing (d := d) (cube q z) X - u

def vacantCount (q : ℕ) (z : V d L) (X : Finset (V d L × Fin 2)) : ℝ :=
  ((cube q z).filter fun x => (x,0) ∉ X ∧ (x,1) ∉ X).card

def eventMass {ι : Type} [Fintype ι] (x : Fiber ι) (a : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, if |a i| ≤ r then ‖x i‖^2 else 0

def countMean {ι : Type} [Fintype ι] (x : Fiber ι) (a b : ι → ℝ) : ℝ :=
  ∑ i, ‖x i‖^2 * |a i - b i|

lemma widen {ι : Type} [Fintype ι] (x : Fiber ι) (a b : ι → ℝ) (r s : ℝ) (hs : 0 < s) :
    eventMass x a r ≤ eventMass x b (r+s) + countMean x a b / s := by
  unfold eventMass countMean
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h0 := div_nonneg (mul_nonneg (sq_nonneg ‖x i‖) (abs_nonneg (a i - b i))) hs.le
  split_ifs with ha hb hb'
  · exact le_add_of_nonneg_right h0
  · rw [zero_add, le_div_iff₀ hs]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have ht := abs_sub_le (b i) (a i) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    linarith
  · exact add_nonneg (sq_nonneg _) h0
  · simpa using h0

theorem one_cube (ψ x : Vec d L) (A : Vec d L →L[ℂ] Vec d L)
    (ν ε ℓ : ℝ) (q : ℕ) (z : V d L) (u r s δ : ℝ)
    (hr : 0 ≤ r) (hs : 0 < s) (hd : 0 ≤ δ)
    (hl : u - r ≤ ε * (rhoStarConst d * ℓ ^ d.toNat))
    (hu : (1-ν) * (rhoStarConst d * ℓ ^ d.toNat) ≤ u + r)
    (hx : ‖x‖ = 1) (hy : A x = ψ) (ha : ∀ y, ‖A y‖ ≤ ‖y‖)
    (hc : ∀ y, ‖A (diagOp (centered (d := d) q z u) y) -
      diagOp (centered (d := d) q z u) (A y)‖ ≤ δ * ‖y‖) :
    middle (d := d) (pureOp ψ) ν ε ℓ q z ≤
      2 * (eventMass x (fun X => vacantCount (d := d) q z X - u) (r+s+s) +
        countMean x (centered (d := d) q z u) (fun X => vacantCount (d := d) q z X - u) / s) +
        2 * (δ / s)^2 := by
  let a := centered (d := d) q z u
  have ht := window_transfer A a hr (show r < r+s by linarith) hd ha hc x
  rw [hx,mul_one,hy,add_sub_cancel_left] at ht
  have hp : middle (d := d) (pureOp ψ) ν ε ℓ q z ≤ eventMass ψ a r := by
    unfold middle eventMass
    dsimp only
    refine Finset.sum_le_sum fun X _ => ?_
    rw [pure_prob]
    split
    · rename_i hm
      have h : |a X| ≤ r := by
        unfold a centered
        rw [abs_le]
        constructor <;> linarith [hm.1,hm.2]
      rw [ite_eq_left h]
    · split <;> [exact sq_nonneg _; exact le_rfl]
  exact hp.trans (ht.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (widen x a _ (r+s) s hs) (by norm_num)) _))

end FixedU
