-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TestLayout
public import FixedU.HPacking
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {K : ℝ} {f : ℕ → ℕ → ℝ}

def dens (d : Dim) (L n : ℕ) := (n:ℝ) / torusSites d L

def modCost (K x y : ℝ) := K * Real.sqrt |x-y|

lemma mod_symm (K x y : ℝ) : modCost K x y = modCost K y x := by
  rw [modCost,modCost,abs_sub_comm]

lemma mod_triangle (hk : 0 ≤ K) (x y z : ℝ) :
    modCost K x z ≤ modCost K x y + modCost K y z := by
  unfold modCost
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hk
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,Real.sq_sqrt (abs_nonneg _),Real.sq_sqrt (abs_nonneg _)]
  linarith only [abs_sub_le x y z,show 0 ≤ 2 * Real.sqrt |x-y| * Real.sqrt |y-z| by positivity]

lemma mod_vanish (K x : ℝ) : modCost K x x = 0 := by simp [modCost]

lemma mod_cont {x : ℝ} (K : ℝ) {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun i => modCost K (v i) x) atTop (𝓝 0) := by
  simpa only [modCost,sub_self,abs_zero,Real.sqrt_zero,mul_zero] using
    ((hv.sub_const x).abs.sqrt.const_mul K)

/-- A candidate upper bound at electron density x controls all nearby
canonical energies on every sufficiently large even torus. -/
def caps (d : Dim) (K : ℝ) (f : ℕ → ℕ → ℝ) (x : ℝ) : Set ℝ :=
  {v | ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ n ≤ 2 * torusSites d L,
    f L n ≤ v + modCost K (dens d L n) x}

def envelope (d : Dim) (K : ℝ) (f : ℕ → ℕ → ℝ) (x : ℝ) := sInf (caps d K f x)

/-- Two boxes can be repeated in arbitrary proportions. Their limiting
surface cost can be made arbitrarily small, uniformly in the sectors. -/
structure Mix (d : Dim) (K : ℝ) (f : ℕ → ℕ → ℝ) : Prop where
  nonneg : 0 ≤ K
  lower : ∃ B : ℝ, ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → B ≤ f L 0
  mix : ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L →
    ∀ n ≤ 2 * torusSites d L, ∀ m ≤ 2 * torusSites d L,
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      a*f L n + b*f L m + δ ∈ caps d K f (a*dens d L n + b*dens d L m)

lemma choose_even {p : ℕ → Prop} (h : ∀ᶠ L in atTop, p L) :
    ∃ L : ℕ, IsEvenTorusSize L ∧ p L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨L,hL,hl,_⟩ := ProbeScale.large_size (by decide : 0 < 1) N
  exact ⟨L,hl,hN _ hL⟩

lemma move_cap (hk : 0 ≤ K) {x v : ℝ} (hv : v ∈ caps d K f x) (y : ℝ) :
    v + modCost K x y ∈ caps d K f y := by
  unfold caps at *
  simp only [Set.mem_ofPred_eq] at *
  filter_upwards [hv] with L hl
  intro he n hn
  linarith only [hl he n hn,mod_triangle hk (dens d L n) y x, mod_symm K x y]

namespace Mix
variable (H : Mix d K f)
include H

lemma repeat_box {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ n ≤ 2 * torusSites d L,
      f L n + δ ∈ caps d K f (dens d L n) := by
  filter_upwards [H.mix δ hd] with L hl
  intro he n hn
  simpa using hl he n hn n hn 1 0 zero_le_one le_rfl (by ring)

lemma bdd (x : ℝ) : BddBelow (caps d K f x) := by
  obtain ⟨B,hB⟩ := H.lower
  refine ⟨B - modCost K 0 x,?_⟩
  intro v hv
  obtain ⟨L,he,h₁,h₂⟩ := choose_even (hB.and hv)
  have h := h₂ he 0 (Nat.zero_le _)
  simp only [dens,Nat.cast_zero,zero_div] at h
  linarith only [h,h₁ he]

lemma nonempty (x : ℝ) : (caps d K f x).Nonempty := by
  obtain ⟨L,he,h⟩ := choose_even (H.repeat_box zero_lt_one)
  exact ⟨_,move_cap H.nonneg (h he 0 (Nat.zero_le _)) x⟩

lemma uniform (x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, IsEvenTorusSize L → ∀ n ≤ 2 * torusSites d L,
      |f L n - envelope d K f x| ≤ δ + modCost K (dens d L n) x := by
  have hs : sInf (caps d K f x) < envelope d K f x + δ := lt_add_of_pos_right _ hd
  obtain ⟨v,hv,hlt⟩ := exists_lt_of_csInf_lt (H.nonempty x) hs
  change ∀ᶠ L : ℕ in atTop, _ at hv
  filter_upwards [hv,H.repeat_box hd] with L h₁ h₂
  intro he n hn
  have hl : envelope d K f x ≤ f L n + δ + modCost K (dens d L n) x :=
    csInf_le (H.bdd x) (move_cap H.nonneg (h₂ he n hn) x)
  rw [abs_le]
  constructor <;> linarith only [hlt,hl,h₁ he n hn]

end Mix

end ExactHubbard.Full
