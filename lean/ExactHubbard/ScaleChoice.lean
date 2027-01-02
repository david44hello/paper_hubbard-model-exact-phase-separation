-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TestLayout
import Mathlib

/-! # Choice of arbitrarily large scales

Section 9, Step 1. With `k` growth steps we cover every target between
`s ^ (15 ^ k)` and `s ^ (60 ^ k)`. These intervals overlap for `k ≥ 2`.
The margins in the exponents absorb the rounding to integer multiples.
-/

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface HubbardCoexistence.Phys
namespace ProbeScale

variable {s t T : ℝ}

private lemma exponent_window {a : ℕ} (hs : 4 ≤ s) (ht : s ^ a ≤ t) :
    ∃ n : ℕ, a ≤ n ∧ s ^ n ≤ t ∧ t < s ^ (n+1) := by
  have hs₁ : 1 < s := by linarith only [hs]
  have ht₁ : 1 ≤ t := (one_le_pow₀ hs₁.le).trans ht
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ht₁ hs₁
  refine ⟨n,?_,hn,hn'⟩
  by_contra! h
  exact hn'.not_ge ((pow_le_pow_right₀ hs₁.le (Nat.succ_le_of_lt h)).trans ht)

/-- Choose the preceding target as an integral power of the base.
If `s ^ n ≤ t < s ^ (n+1)`, the exponent `min (n / 15) b` suffices. -/
private lemma previous_target {a b : ℕ} (hs : 4 ≤ s) (ha : 0 < a) (hab : a ≤ b)
    (hl : s ^ (a * 15) ≤ t) (hh : t ≤ s ^ (b * 60)) :
    ∃ u : ℝ, s ^ a ≤ u ∧ u ≤ s ^ b ∧ u ^ 15 ≤ t ∧ t ≤ u ^ 60 := by
  have hs₁ : 1 ≤ s := by linarith only [hs]
  obtain ⟨n,han,hn,hn'⟩ := exponent_window hs hl
  have hm : a ≤ n / 15 := by omega
  refine ⟨s ^ min (n / 15) b, pow_le_pow_right₀ hs₁ (le_min hm hab),
    pow_le_pow_right₀ hs₁ (min_le_right _ _), ?_, ?_⟩
  · rw [← pow_mul]
    have hmn : min (n / 15) b * 15 ≤ n :=
      (Nat.mul_le_mul_right 15 (min_le_left _ _)).trans (Nat.div_mul_le_self n 15)
    exact (pow_le_pow_right₀ hs₁ hmn).trans hn
  · rw [← pow_mul]
    rcases le_total (n / 15) b with h|h
    · rw [min_eq_left h]
      have he : n + 1 ≤ n / 15 * 60 := by omega
      exact hn'.le.trans (pow_le_pow_right₀ hs₁ he)
    · rw [min_eq_right h]
      exact hh

/-- Round the target upwards to a multiple of the preceding actual side.
The estimate `(2*u)^10 ≤ u^15` holds already at `u = 4`. -/
private lemma rounded_step {u x : ℝ} (hu : 4 ≤ u) (hx : x ∈ Set.Icc u (2*u))
    (hl : u ^ 15 ≤ t) (hh : t ≤ u ^ 60) :
    ∃ m : ℕ, 0 < m ∧ x ^ 10 ≤ (m:ℝ) * x ∧ (m:ℝ) * x ≤ x ^ 100 ∧
      (m:ℝ) * x ∈ Set.Icc t (2*t) := by
  have hu₁ : 1 ≤ u := by linarith only [hu]
  have hu₀ : 0 ≤ u := zero_le_one.trans hu₁
  have hx₁ : 1 ≤ x := hu₁.trans hx.1
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have h₂ : (2:ℝ)^10 ≤ u^5 :=
    (by norm_num : (2:ℝ)^10 ≤ 4^5).trans (pow_le_pow_left₀ (by norm_num) hu 5)
  have hxt : x ^ 10 ≤ t := by
    calc
      x ^ 10 ≤ (2*u)^10 := pow_le_pow_left₀ hx₀.le hx.2 _
      _ = (2:ℝ)^10 * u^10 := mul_pow _ _ _
      _ ≤ u^5 * u^10 := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hu₀ _)
      _ = u^15 := (pow_add u 5 10).symm
      _ ≤ t := hl
  have htx : 2*t ≤ x ^ 100 := by
    calc
      2*t ≤ 2*u^60 := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ ≤ u*u^60 := mul_le_mul_of_nonneg_right (by linarith only [hu])
        (pow_nonneg hu₀ _)
      _ = u^61 := (pow_succ' u 60).symm
      _ ≤ u^100 := pow_le_pow_right₀ hu₁ (by decide)
      _ ≤ x^100 := pow_le_pow_left₀ hu₀ hx.1 _
  have hle : x ≤ t :=
    (le_self_pow₀ hx₁ (by decide : (10:ℕ) ≠ 0)).trans hxt
  have hp : 0 < t / x := div_pos (hx₀.trans_le hle) hx₀
  let m := ⌈t / x⌉₊
  have hm : t ≤ (m:ℝ) * x := (div_le_iff₀ hx₀).mp (Nat.le_ceil _)
  have hm' : (m:ℝ) * x ≤ 2*t := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hp.le) hx₀
    rw [add_mul,div_mul_cancel₀ _ hx₀.ne',one_mul] at h
    exact h.le.trans (by linarith only [hle])
  exact ⟨m,Nat.ceil_pos.mpr hp,hxt.trans hm,hm'.trans htx,⟨hm,hm'⟩⟩

/-- Every target in the indicated interval can be attained to within
a factor two using exactly `k` growth steps. The integer multipliers
remain positive and nested at every index. -/
theorem scale_choice_fixed (hs : 4 ≤ s) (k : ℕ) :
    ∀ t : ℝ, s ^ (15^k : ℕ) ≤ t → t ≤ s ^ (60^k : ℕ) →
      ∃ f : ℕ → ℕ, f 0 = 1 ∧ (∀ i, 0 < f i) ∧ (∀ i, f i ∣ f (i+1)) ∧
        (∀ i < k, ((f i:ℝ)*s)^10 ≤ (f (i+1):ℝ)*s ∧
          (f (i+1):ℝ)*s ≤ ((f i:ℝ)*s)^100) ∧
        (f k:ℝ)*s ∈ Set.Icc t (2*t) := by
  induction k with
  | zero =>
    intro t hl hh
    simp only [pow_zero,pow_one] at hl hh
    have he : t = s := le_antisymm hh hl
    subst t
    refine ⟨fun _ => 1,rfl,fun _ => Nat.zero_lt_one,fun _ => dvd_refl _,?_,?_⟩
    · intro i hi
      exact (Nat.not_lt_zero i hi).elim
    · change ((1:ℕ):ℝ) * s ∈ Set.Icc s (2*s)
      rw [Nat.cast_one,one_mul]
      exact ⟨le_rfl,by linarith only [hs]⟩
  | succ k ih =>
    intro t hl hh
    rw [pow_succ (15:ℕ) k] at hl
    rw [pow_succ (60:ℕ) k] at hh
    have ha : 0 < (15:ℕ)^k := by positivity
    have hab : (15:ℕ)^k ≤ 60^k := Nat.pow_le_pow_left (by decide) k
    obtain ⟨u,hu₁,hu₂,hl',hh'⟩ := previous_target hs ha hab hl hh
    have hs₁ : 1 ≤ s := by linarith only [hs]
    have hu : 4 ≤ u := hs.trans ((le_self_pow₀ hs₁ ha.ne').trans hu₁)
    obtain ⟨f,h₀,hp,hd,hg,hf⟩ := ih u hu₁ hu₂
    obtain ⟨m,hm,hm₁,hm₂,hmt⟩ := rounded_step hu hf hl' hh'
    let g (i : ℕ) := if i ≤ k then f i else m * f k
    have hbefore (i : ℕ) (hi : i ≤ k) : g i = f i := by
      simp [g,hi]
    have hafter (i : ℕ) (hi : k < i) : g i = m * f k := by
      simp [g,not_le.mpr hi]
    have hside : (g (k+1):ℝ)*s = (m:ℝ) * ((f k:ℝ)*s) := by
      rw [hafter (k+1) (Nat.lt_succ_self k),Nat.cast_mul,mul_assoc]
    refine ⟨g,(hbefore 0 (Nat.zero_le _)).trans h₀,?_,?_,?_,?_⟩
    · intro i
      rcases le_or_gt i k with hi|hi
      · rw [hbefore i hi]
        exact hp i
      · rw [hafter i hi]
        exact Nat.mul_pos hm (hp k)
    · intro i
      rcases lt_trichotomy i k with hi|hi|hi
      · rw [hbefore i hi.le,hbefore (i+1) (Nat.succ_le_of_lt hi)]
        exact hd i
      · subst i
        rw [hbefore k le_rfl,hafter (k+1) (Nat.lt_succ_self k)]
        exact dvd_mul_left _ _
      · simpa only [hafter i hi,hafter (i+1) (by omega)] using
          (dvd_refl (m * f k))
    · intro i hi
      by_cases hij : i < k
      · rw [hbefore i hij.le,hbefore (i+1) (Nat.succ_le_of_lt hij)]
        exact hg i hij
      · have he : i = k := by omega
        subst i
        rw [hside,hbefore k le_rfl]
        exact ⟨hm₁,hm₂⟩
    · rw [hside]
      exact hmt

private lemma exponent_overlap {k : ℕ} (hk : 2 ≤ k) :
    (15:ℕ)^(k+1) ≤ 60^k := by
  have h₄ : 15 ≤ (4:ℕ)^k :=
    (by decide : 15 ≤ (4:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) hk)
  calc
    (15:ℕ)^(k+1) = 15^k * 15 := pow_succ _ _
    _ ≤ 15^k * 4^k := Nat.mul_le_mul_left _ h₄
    _ = 60^k := (mul_pow (15:ℕ) 4 k).symm

/-- Uniform choice of scales with prescribed minimum depth.
The threshold depends only on the upper bound for the base side and
the required depth. -/
theorem scale_choice_ge (K : ℕ) (hs : 4 ≤ s) (hsT : s ≤ T)
    (ht : T ^ (15 ^ max 2 K : ℕ) ≤ t) :
    ∃ k : ℕ, K ≤ k ∧ ∃ f : ℕ → ℕ,
      f 0 = 1 ∧ (∀ i, 0 < f i) ∧ (∀ i, f i ∣ f (i+1)) ∧
      (∀ i < k, ((f i:ℝ)*s)^10 ≤ (f (i+1):ℝ)*s ∧
        (f (i+1):ℝ)*s ≤ ((f i:ℝ)*s)^100) ∧
      (f k:ℝ)*s ∈ Set.Icc t (2*t) := by
  have hs₁ : 1 ≤ s := by linarith only [hs]
  have hs₀ : 0 ≤ s := zero_le_one.trans hs₁
  have hst : s ^ (15 ^ max 2 K : ℕ) ≤ t :=
    (pow_le_pow_left₀ hs₀ hsT _).trans ht
  obtain ⟨n,hn,hn₁,hn₂⟩ := exponent_window hs hst
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  let k := Nat.log 15 n
  have hkl : 15 ^ k ≤ n := Nat.pow_log_le_self 15 hn₀.ne'
  have hkh : n < 15 ^ (k+1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < (15:ℕ)) n
  have hk : max 2 K ≤ k := by
    by_contra! h
    have hpow : (15:ℕ)^(k+1) ≤ 15 ^ max 2 K :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
    exact hkh.not_ge (hpow.trans hn)
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hkn : n+1 ≤ 60^k :=
    (Nat.succ_le_of_lt hkh).trans (exponent_overlap hk₂)
  refine ⟨k,(le_max_right _ _).trans hk,scale_choice_fixed hs k t ?_ ?_⟩
  · exact (pow_le_pow_right₀ hs₁ hkl).trans hn₁
  · exact hn₂.le.trans (pow_le_pow_right₀ hs₁ hkn)

/-- Section 9, Step 1, with the explicit uniform threshold `T^225`. -/
theorem scale_choice (hs : 4 ≤ s) (hsT : s ≤ T) (ht : T ^ 225 ≤ t) :
    ∃ k : ℕ, ∃ f : ℕ → ℕ,
      f 0 = 1 ∧ (∀ i, 0 < f i) ∧ (∀ i, f i ∣ f (i+1)) ∧
      (∀ i < k, ((f i:ℝ)*s)^10 ≤ (f (i+1):ℝ)*s ∧
        (f (i+1):ℝ)*s ≤ ((f i:ℝ)*s)^100) ∧
      (f k:ℝ)*s ∈ Set.Icc t (2*t) := by
  have ht' : T ^ (15 ^ max 2 0 : ℕ) ≤ t := by
    rw [show (15 ^ max 2 0 : ℕ) = 225 by decide]
    exact ht
  obtain ⟨k,_,hf⟩ := scale_choice_ge 0 hs hsT ht'
  exact ⟨k,hf⟩

/-- The threshold is chosen before both the target and the base side. -/
theorem scale_choice_uniform (hT : 4 ≤ T) (K : ℕ) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t : ℝ, t₀ ≤ t → ∀ s : ℝ, 4 ≤ s → s ≤ T →
      ∃ k : ℕ, K ≤ k ∧ ∃ f : ℕ → ℕ,
        f 0 = 1 ∧ (∀ i, 0 < f i) ∧ (∀ i, f i ∣ f (i+1)) ∧
        (∀ i < k, ((f i:ℝ)*s)^10 ≤ (f (i+1):ℝ)*s ∧
          (f (i+1):ℝ)*s ≤ ((f i:ℝ)*s)^100) ∧
        (f k:ℝ)*s ∈ Set.Icc t (2*t) := by
  refine ⟨T ^ (15 ^ max 2 K : ℕ),one_le_pow₀ (by linarith only [hT]),?_⟩
  intro t ht s hs hsT
  exact scale_choice_ge K hs hsT ht

end ProbeScale
end ExactHubbard
