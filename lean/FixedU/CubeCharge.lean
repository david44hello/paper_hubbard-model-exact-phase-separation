-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import WeakExchange.TruncatedPair
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

/- Based on [J] FirstCap at c5163b4efcea824ee82f9184bb3ce7d4b0aca2ea.
Use the physical volume and area powers in both dimensions. -/
namespace Marginal.Cube
variable {Ω : Type} [Fintype Ω]

/-- The excess heat and the bad-cell charge both enter through the
same truncated quantity. A separate area bound caps the empty shell. -/
private lemma cap {d : Dim} {π : Law Ω} {p : Ω → ℝ} {s m A k X γ : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hA : 0 ≤ A) (hX : 0 ≤ X) (hγ : X ≤ γ)
    (hp : π.mean p ≤ A + k/s*X) :
    π.mean (fun i => min (p i) (m*s^(d.toNat-1))) ≤ A + max k m/s*min γ (s^d.toNat) := by
  have h := TruncatedPair.min_scale_div_s_le (d := d) (k := k) hs hX hm
  refine (TruncatedPair.Law.mean_min_le π p (m*s^(d.toNat-1))).trans ?_
  refine (min_le_min_right _ hp).trans ?_
  refine (TruncatedPair.min_add_le_add_min hA (by positivity)).trans ?_
  exact add_le_add le_rfl (h.trans (mul_le_mul_of_nonneg_left (min_le_min_right _ hγ)
    (div_nonneg (hm.le.trans (le_max_right _ _)) hs.le)))

/-- A hot flag is set using two expectations before the labels are
drawn. The displayed price has already been averaged over spin directions. -/
def charge (d : Dim) (s w a c b : ℝ) (Q B V : ℝ) : ℝ :=
  (if s^(d.toNat-1) < Q+B then a*s^(d.toNat-1) else c*Q+b*B) + c*V + c/w*s^(d.toNat-1)

def area (a c A : ℝ) := max c (2*a)*A+c
def excess (a c b D F G m : ℝ) :=
  max c (2*a)*max D 1 + max b (2*a)*max F 1 + c*max G m

theorem mean_charge (d : Dim) (π : Law Ω) {Q B V : Ω → ℝ}
    {s w a c b A D E F G m v β X : ℝ}
    (hs : 0 < s) (hw : 0 < w) (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (hm : 0 < m)
    (hv : 0 ≤ v) (hβ : 0 ≤ β) (hX : 0 ≤ X)
    (hq : ∀ i, 0 < π.weight i → 0 ≤ Q i) (hbad : ∀ i, 0 < π.weight i → 0 ≤ B i)
    (hcap : ∀ i, 0 < π.weight i → V i ≤ m*s^(d.toNat-1))
    (hQ : π.mean Q ≤ A/w*s^(d.toNat-1) + D/s*X) (hB : π.mean B ≤ F/s*β)
    (hV : π.mean V ≤ E/s*v + G/s*β) :
    π.mean (fun i => charge d s w a c b (Q i) (B i) (V i)) ≤
      area a c A/w*s^(d.toNat-1) + (c*E)/s*v + excess a c b D F G m/s*min (β+X) (s^d.toNat) := by
  have hq' := cap (d := d) (k := D) hs zero_lt_one (by positivity : 0 ≤ A/w*s^(d.toNat-1)) hX
    (le_add_of_nonneg_left hβ) hQ
  have hb' := cap (d := d) (k := F) hs zero_lt_one le_rfl hβ (le_add_of_nonneg_right hX)
    (by rw [zero_add]; exact hB : π.mean B ≤ 0+F/s*β)
  have hv' := cap (d := d) (k := G) hs hm (by positivity : 0 ≤ E/s*v) hβ
    (le_add_of_nonneg_right hX) hV
  rw [one_mul] at hq'
  rw [one_mul,zero_add] at hb'
  have h (i) (hi : 0 < π.weight i) :
      charge d s w a c b (Q i) (B i) (V i) ≤
      max c (2*a)*min (Q i) (s^(d.toNat-1)) + max b (2*a)*min (B i) (s^(d.toNat-1)) +
        c*min (V i) (m*s^(d.toNat-1)) + c/w*s^(d.toNat-1) := by
    have hx := TruncatedPair.hot_or_cold_bracket_le (Z := 0) (c_Z := 0)
      (hq i hi) (hbad i hi) (pow_nonneg hs.le (d.toNat-1)) ha hc hb hc
      (show 0 ≤ 0/w*s^(d.toNat-1) by simp) (hcap i hi)
    unfold charge
    simp only [mul_zero,add_zero,zero_div,zero_mul] at hx
    refine add_le_add ?_ le_rfl
    split_ifs at hx ⊢ <;> exact hx
  refine (π.mean_le h).trans ?_
  simp only [Law.mean_add,Law.mean_scale,Law.mean_const]
  have h₁ := mul_le_mul_of_nonneg_left hq' (hc.trans (le_max_left _ (2*a)))
  have h₂ := mul_le_mul_of_nonneg_left hb' (hb.trans (le_max_left _ (2*a)))
  have h₃ := mul_le_mul_of_nonneg_left hv' hc
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) le_rfl).trans_eq ?_
  unfold area excess
  ring


end Marginal.Cube

end FixedU
