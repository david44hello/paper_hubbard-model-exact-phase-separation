-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PacketTail
public import ExactHubbard.LocalMotion
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c : ℝ} {i : ℕ} {a : V d L} {X : Occupation d L} {S : SetOfSites d L}

lemma osc_bound (β : Occupation d L → ℝ) {P : ℝ} (hp : 0 ≤ P)
    (h : ∀ Y, compatible (d := d) X Y S → (β Y - β X)^2 ≤ P) :
    Osc (d := d) β X S ^ 2 ≤ 4*P := by
  have hid : compatible (d := d) X X S := ⟨fun _ _ => rfl,rfl⟩
  have hu : Osc (d := d) β X S ≤ 2 * Real.sqrt P := by
    apply csSup_le
    · exact ⟨_,X,X,hid,hid,rfl⟩
    rintro _ ⟨Y,W,hy,hw,rfl⟩
    have h₁ : |β Y - β X| ≤ Real.sqrt P :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h Y hy)
    have h₂ : |β W - β X| ≤ Real.sqrt P :=
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact h W hw)
    linarith only [h₁,h₂,abs_sub_le (β Y) (β X) (β W),abs_sub_comm (β X) (β W)]
  have hl : 0 ≤ Osc (d := d) β X S := by
    refine le_csSup ?_ ⟨X,X,hid,hid,by simp⟩
    refine (Set.finite_range (fun z : Occupation d L × Occupation d L =>
      |β z.1 - β z.2|)).bddAbove.mono ?_
    rintro _ ⟨a,b,_,_,rfl⟩
    exact ⟨(a,b),rfl⟩
  apply (pow_le_pow_left₀ hl hu 2).trans_eq
  rw [mul_pow,Real.sq_sqrt hp]; ring

def testAngle (U b c : ℝ) (i : ℕ) (a : V d L) (low : Bool) (X : Occupation d L) :=
  G.angle U b c i low (G.u U X i a)

lemma osc_zero (U b c : ℝ) (low : Bool) (hd : Disjoint S (G.support i a)) :
    Osc (d := d) (G.testAngle U b c i a low) X S ^ 2 = 0 := by
  refine le_antisymm ?_ (sq_nonneg _)
  have hh := osc_bound (G.testAngle U b c i a low) (X := X) (S := S) le_rfl
    (fun Y h => by simp [testAngle,G.u_eq_of_disjoint U h hd])
  simpa using hh

def coeff (U b c : ℝ) (i : ℕ) (a : V d L) (low : Bool) (X : Occupation d L) : ℝ :=
  128 * G.steep U b c i ^ 2 * (motion d / ((G.q:ℝ) * G.scale U i ^ d.toNat)) ^ 2 *
    G.strength U b c i low (G.u U X i a)

lemma coeff_nn (U b c : ℝ) (i : ℕ) (a : V d L) (low : Bool) (X : Occupation d L) :
    0 ≤ G.coeff U b c i a low X :=
  mul_nonneg (by positivity) (G.strength_nn _ _ _ _ _ _)

def surcharge (U b c : ℝ) (i : ℕ) (s : ℝ) :=
  s^4 * Real.exp (2*G.expLoss U b c i s)

theorem osc_price (hcan : G.Canonical) (hq : 2*G.q ≤ L) (hi : i ≤ G.k)
    (ha : a ∈ G.centers i) (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hK : 1 ≤ G.steep U b c i * (gap b i / 12)) (low : Bool) (X : Occupation d L)
    (hS : ((torusGraph d.toNat L).induce (S : Set (V d L))).Connected) :
    Osc (d := d) (G.testAngle U b c i a low) X S ^ 2 ≤
      G.coeff U b c i a low X * G.surcharge U b c i S.card := by
  let t := (S.card:ℝ)
  let V := G.strength U b c i low (G.u U X i a)
  have hv : 0 ≤ V := G.strength_nn _ _ _ _ _ _
  have hr := Sec1.rhoStarConst_pos d
  have hs := G.positive_scale hu i
  have hp : 0 ≤ G.packet U i t := by unfold packet t; positivity
  let P := 32 * G.steep U b c i ^ 2 * G.packet U i t ^ 2 *
    Real.exp (2*G.expLoss U b c i t) * V
  have hP : 0 ≤ P := by unfold P; positivity
  refine (osc_bound _ hP ?_).trans ?_
  · intro Y hY
    have hmove := G.local_motion hcan hi ha hq hu hS hY
    rw [abs_sub_comm] at hmove
    exact G.response hb hK hmove low
  · have hh := pow_le_pow_left₀ hp (G.packet_bound hu i (Nat.cast_nonneg S.card)) 2
    have h' := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*32 * G.steep U b c i ^ 2 *
      Real.exp (2*G.expLoss U b c i t) * V by positivity)
    unfold P coeff surcharge
    unfold V t at *
    simp only [div_eq_mul_inv] at h' ⊢
    linarith only [h']

end ExactHubbard.Layout
