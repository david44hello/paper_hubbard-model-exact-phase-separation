-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.NoPayment
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {i : ℕ} {a : V d L} {U b : ℝ}
  {X : Occupation d L} {A : SetOfSites d L} {m : Mark}

def solid (s : G.Record) (A : SetOfSites d L) (m : Mark) : Prop :=
  (m = .full ∨ m = .low) ∧ ∀ x ∈ A, G.kind s x = markKind m

lemma solid_mean (hs : G.reached s) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hsol : G.solid s A m) (hsub : G.baseSet i a ⊆ A) (hp : G.tag s i a ≠ .none) :
    (m = .full → 1-2*b ≤ G.u U X i a) ∧ (m = .low → G.u U X i a ≤ 2*b/6) := by
  obtain ⟨hl,hh⟩ := G.block_bound hs hx hu hb.1 (by have := hb.1; positivity : 0 ≤ 2*b)
    (margin_range hb.1 i).2 hi ha hp
  have hk (x) (hm : x ∈ G.baseSet i a) := hsol.2 x (hsub hm)
  have hm : ∑ x ∈ G.baseSet i a, G.mixCost U s X x = 0 := by
    apply Finset.sum_eq_zero
    intro x h
    rcases hsol.1 with rfl|rfl <;> simp [mixCost,hk x h,markKind]
  have hpos : (0:ℝ) < (G.baseSet i a).card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a,G.center_base hi ha⟩)
  constructor
  · rintro rfl
    have hv : ∀ x ∈ G.baseSet i a, G.lo (2*b) s x = 1-2*b :=
      fun x h => by simp [lo,hk x h,markKind]
    rw [Finset.sum_add_distrib,hm,add_zero,Finset.sum_congr rfl hv,
      Finset.sum_const,nsmul_eq_mul,G.block_sum hu X hi ha] at hl
    exact le_of_mul_le_mul_left hl hpos
  · rintro rfl
    have hv : ∀ x ∈ G.baseSet i a, G.hiField (2*b) s x = 2*b/6 :=
      fun x h => by simp [hiField,hk x h,markKind]
    rw [Finset.sum_sub_distrib,hm,sub_zero,Finset.sum_congr rfl hv,
      Finset.sum_const,nsmul_eq_mul,G.block_sum hu X hi ha] at hh
    exact le_of_mul_le_mul_left hh hpos

lemma solid_read (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hz : G.pay U s X A = 0) (hsol : G.solid s A m)
    (hsub : G.baseSet i a ⊆ A) (hp : G.tag s i a ≠ .none) : G.tag s i a = m := by
  obtain ⟨hl,hh⟩ := G.solid_mean (G.leaf_reached hs) hx hu hb hi ha hsol hsub hp
  have hf := hx i hi a ha
  have hmargin := (margin_range hb.1 i).2
  rcases G.no_mixed hs hx hu hb hi ha hz hsub hp with h|h
  · rcases hsol.1 with he|he
    · exact h.trans he.symm
    simp only [h] at hf
    linarith only [hh he,hf.1,hmargin,hb.2]
  · rcases hsol.1 with he|he
    · simp only [h] at hf
      linarith only [hl he,(abs_le.mp hf).2,hmargin,hb.2]
    exact h.trans he.symm

end ExactHubbard.Layout
