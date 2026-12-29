-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Tree
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace Layout

/-- The scalar ramp of Section 4, with linear and exponential intervals
of length `h` and a plateau at `π/2`. -/
def ramp (K h x : ℝ) : ℝ :=
  let ε := Real.pi/2 * Real.exp (-K*h)
  if x ≤ h then ε * (max 0 x / h)
  else min (Real.pi/2) (ε * Real.exp (K*(x-h)))

lemma ramp_mem_Icc {K h : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (x : ℝ) :
    ramp K h x ∈ Set.Icc 0 (Real.pi/2) := by
  have hp : 0 ≤ Real.pi/2 := (half_pos Real.pi_pos).le
  have he : 0 ≤ Real.pi/2 * Real.exp (-K*h) :=
    mul_nonneg hp (Real.exp_pos _).le
  dsimp only [ramp]
  by_cases hx : x ≤ h
  · rw [ite_eq_left hx]
    have hq : max 0 x / h ≤ 1 :=
      (div_le_one hh).mpr (max_le hh.le hx)
    have ht : Real.exp (-K*h) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) hh.le)
    exact ⟨mul_nonneg he (div_nonneg (le_max_left _ _) hh.le),
      (mul_le_of_le_one_right he hq).trans (mul_le_of_le_one_right hp ht)⟩
  · rw [ite_eq_right hx]
    exact ⟨le_min hp (mul_nonneg he (Real.exp_pos _).le), min_le_left _ _⟩

/-- Length traversed in an interval of length `h` starting at zero. -/
private def rampPart (h x : ℝ) := min h (max 0 x)

private lemma rampPart_dist (h x y : ℝ) :
    |rampPart h y - rampPart h x| ≤ |y-x| := by
  unfold rampPart
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self,abs_zero]
    exact abs_nonneg _
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ le_rfl)
    rw [sub_self,abs_zero]
    exact abs_nonneg _

/-- Separate the linear increment from the exponential increment.
Clipping the second interval accounts for the upper plateau. -/
private lemma ramp_split {K h : ℝ} (hh : 0 < h) (hK : 0 ≤ K) (x : ℝ) :
    let ε := Real.pi/2 * Real.exp (-K*h)
    ramp K h x + ε =
      ε * (rampPart h x / h) + ε * Real.exp (K * rampPart h (x-h)) := by
  intro ε
  change (if x ≤ h then ε * (max 0 x / h)
    else min (Real.pi/2) (ε * Real.exp (K*(x-h)))) + ε = _
  by_cases hx : x ≤ h
  · have h₁ : rampPart h x = max 0 x :=
      min_eq_right (max_le hh.le hx)
    have h₂ : rampPart h (x-h) = 0 := by
      rw [rampPart,max_eq_left (sub_nonpos.mpr hx),min_eq_right hh.le]
    rw [ite_eq_left hx,h₁,h₂,mul_zero,Real.exp_zero,mul_one]
  · have hxh : h ≤ x := (lt_of_not_ge hx).le
    have h₁ : rampPart h x = h :=
      min_eq_left (hxh.trans (le_max_right _ _))
    have h₂ : rampPart h (x-h) = min h (x-h) := by
      rw [rampPart,max_eq_right (sub_nonneg.mpr hxh)]
    have he : 0 ≤ ε := mul_nonneg (half_pos Real.pi_pos).le (Real.exp_pos _).le
    have htop : ε * Real.exp (K*h) = Real.pi/2 := by
      dsimp only [ε]
      rw [mul_assoc,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,mul_one]
    have hm : Monotone (fun t : ℝ => ε * Real.exp (K*t)) := by
      intro a b hab
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hK)) he
    rw [ite_eq_right hx,h₁,h₂,div_self hh.ne',mul_one]
    rcases le_total (x-h) h with ht | ht
    · have hle : ε * Real.exp (K*(x-h)) ≤ Real.pi/2 :=
        (hm ht).trans htop.le
      rw [min_eq_right hle,min_eq_right ht,add_comm]
    · have hle : Real.pi/2 ≤ ε * Real.exp (K*(x-h)) :=
        htop.symm.le.trans (hm ht)
      rw [min_eq_left hle,min_eq_left ht,htop,add_comm]

private lemma ramp_exp_change {a b t : ℝ} (h : |b-a| ≤ t) :
    |Real.exp b - Real.exp a| ≤ Real.exp a * (t * Real.exp t) := by
  have ht : 0 ≤ t := (abs_nonneg _).trans h
  have he : |Real.exp (b-a) - 1| ≤ t * Real.exp t := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [(abs_le.mp h).1,Real.add_one_le_exp (b-a),
        le_mul_of_one_le_right ht (Real.one_le_exp ht)]
    · have hu := Real.exp_le_exp.mpr (abs_le.mp h).2
      have hm := mul_le_mul_of_nonneg_right
        (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hm
      linarith only [hu,hm]
  calc
    |Real.exp b - Real.exp a| = |Real.exp a * (Real.exp (b-a) - 1)| := by
      rw [mul_sub,mul_one,← Real.exp_add,show a + (b-a) = b by ring]
    _ ≤ _ := by
      rw [abs_mul,abs_of_pos (Real.exp_pos a)]
      exact mul_le_mul_of_nonneg_left he (Real.exp_pos a).le

/-- The angle change at a base point `x`, with any upper bound `δ`
on the displacement. -/
lemma ramp_change_of_le {K h x y δ : ℝ} (hh : 0 < h) (hKh : 1 ≤ K*h)
    (hxy : |y-x| ≤ δ) :
    |ramp K h y - ramp K h x| ≤
      4*K*δ * Real.exp (K*δ) *
        (Real.sin (ramp K h x) + Real.pi/2 * Real.exp (-K*h)) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (zero_le_one.trans hKh) hh
  have hd : 0 ≤ δ := (abs_nonneg _).trans hxy
  have hKd : 0 ≤ K*δ := mul_nonneg hK hd
  let ε := Real.pi/2 * Real.exp (-K*h)
  let A (z : ℝ) := ε * (rampPart h z / h)
  let t (z : ℝ) := K * rampPart h (z-h)
  let B (z : ℝ) := ε * Real.exp (t z)
  have he : 0 ≤ ε := mul_nonneg (half_pos Real.pi_pos).le (Real.exp_pos _).le
  have hsplit (z : ℝ) : ramp K h z + ε = A z + B z :=
    ramp_split hh hK z
  have hA : |A y - A x| ≤ ε * (K*δ * Real.exp (K*δ)) := by
    dsimp only [A]
    rw [← mul_sub,abs_mul,abs_of_nonneg he,← sub_div,abs_div,abs_of_pos hh]
    refine mul_le_mul_of_nonneg_left ?_ he
    calc
      |rampPart h y - rampPart h x| / h ≤ δ / h :=
        div_le_div_of_nonneg_right ((rampPart_dist h x y).trans hxy) hh.le
      _ ≤ K*δ := by
        rw [div_le_iff₀ hh]
        linarith only [mul_le_mul_of_nonneg_right hKh hd]
      _ ≤ K*δ * Real.exp (K*δ) :=
        le_mul_of_one_le_right hKd (Real.one_le_exp hKd)
  have ht : |t y - t x| ≤ K*δ := by
    dsimp only [t]
    rw [← mul_sub,abs_mul,abs_of_nonneg hK]
    refine mul_le_mul_of_nonneg_left ((rampPart_dist h (x-h) (y-h)).trans ?_) hK
    rw [sub_sub_sub_cancel_right]
    exact hxy
  have hB : |B y - B x| ≤ B x * (K*δ * Real.exp (K*δ)) := by
    dsimp only [B]
    rw [← mul_sub,abs_mul,abs_of_nonneg he,mul_assoc ε (Real.exp (t x))]
    exact mul_le_mul_of_nonneg_left (ramp_exp_change ht) he
  have hscale : ε + B x ≤ 4 * (Real.sin (ramp K h x) + ε) := by
    have hp : 0 ≤ rampPart h x := le_min hh.le (le_max_left 0 x)
    have ha : 0 ≤ A x := mul_nonneg he (div_nonneg hp hh.le)
    have hx := ramp_mem_Icc hh hK x
    have hc : (1:ℝ)/2 ≤ 2 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith only [Real.pi_lt_four]
    have hs := (mul_le_mul_of_nonneg_right hc hx.1).trans
      (Real.mul_le_sin hx.1 hx.2)
    linarith only [hs,hx.1,hsplit x,ha,he]
  calc
    |ramp K h y - ramp K h x| = |(A y - A x) + (B y - B x)| := by
      congr 1
      linarith only [hsplit x,hsplit y]
    _ ≤ |A y - A x| + |B y - B x| := abs_add_le _ _
    _ ≤ (ε + B x) * (K*δ * Real.exp (K*δ)) := by
      rw [add_mul]
      exact add_le_add hA hB
    _ ≤ (4 * (Real.sin (ramp K h x) + ε)) * (K*δ * Real.exp (K*δ)) :=
      mul_le_mul_of_nonneg_right hscale (mul_nonneg hKd (Real.exp_pos _).le)
    _ = _ := by
      dsimp only [ε]
      ring

lemma ramp_change {K h : ℝ} (hh : 0 < h) (hKh : 1 ≤ K*h) (x y : ℝ) :
    |ramp K h y - ramp K h x| ≤
      4*K*|y-x| * Real.exp (K*|y-x|) *
        (Real.sin (ramp K h x) + Real.pi/2 * Real.exp (-K*h)) :=
  ramp_change_of_le hh hKh (le_refl |y-x|)

variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

/-- Both window arguments in `angle` are nonexpanding.
The steepness condition implies positivity of the transition width. -/
lemma angle_change_of_le {U b c : ℝ} {i : ℕ} (low : Bool)
    (hK : 1 ≤ G.steep U b c i * (gap b i / 12))
    {u v δ : ℝ} (huv : |v-u| ≤ δ) :
    |G.angle U b c i low v - G.angle U b c i low u| ≤
      4 * G.steep U b c i * δ * Real.exp (G.steep U b c i * δ) *
        (Real.sin (G.angle U b c i low u) + G.noise U b c i) := by
  have hs : 0 ≤ G.steep U b c i := Real.sqrt_nonneg _
  have hh : 0 < gap b i / 12 :=
    pos_of_mul_pos_right (zero_lt_one.trans_le hK) hs
  let r (z : ℝ) :=
    if low then |z| - mid b i / 6 else max (1 - mid b i - z) (z - 2 - mid b i)
  have hr : |r v - r u| ≤ |v-u| := by
    by_cases hl : low = true
    · simp only [r,ite_eq_left hl,sub_sub_sub_cancel_right]
      exact abs_abs_sub_abs_le_abs_sub v u
    · simp only [r,ite_eq_right hl]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · rw [sub_sub_sub_cancel_left,abs_sub_comm]
      · rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  simpa only [angle,noise,ramp,r,mul_div_assoc] using
    (ramp_change_of_le hh hK (hr.trans huv))

lemma angle_change {U b c : ℝ} {i : ℕ} (low : Bool)
    (hK : 1 ≤ G.steep U b c i * (gap b i / 12)) (u v : ℝ) :
    |G.angle U b c i low v - G.angle U b c i low u| ≤
      4 * G.steep U b c i * |v-u| * Real.exp (G.steep U b c i * |v-u|) *
        (Real.sin (G.angle U b c i low u) + G.noise U b c i) :=
  G.angle_change_of_le low hK (le_refl |v-u|)

end Layout

end ExactHubbard
