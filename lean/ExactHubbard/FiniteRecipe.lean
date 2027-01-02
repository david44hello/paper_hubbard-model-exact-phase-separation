-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Assembly
public import ExactHubbard.RemovalSum
public import FixedU.RecipeCut
public import FixedU.LocalBracket
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Full
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

variable {d : Dim} {L r : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

def onsite (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) : Family d L :=
  fun S => ∑ x : V d L, if {x} = S then (U:ℂ) • doubleOp x else 0

def dot (d : Dim) (U : ℝ) : Recipe d :=
  [⟨{0},pSmul (U:ℂ) (pDouble ⟨0,by simp⟩)⟩]

lemma fits_dot (d : Dim) (U : ℝ) (hr : 1 ≤ r) : BeforeCut.Fits r (dot d U) := by
  intro sh hs
  simp only [dot,List.mem_singleton] at hs
  subst sh
  simp [hr]

lemma dot_eq (U : ℝ) (S : SetOfSites d L) :
    localTerm (dot d U) S = onsite d L U S := by
  simp [dot,localTerm,realize_pSmul,realize_pDouble,place_zero,onsite]

lemma onsite_total (U : ℝ) :
    total (onsite d L U) = (U:ℂ) • D d L := by
  unfold total onsite
  rw [Finset.sum_comm,D,Finset.smul_sum]
  simp

def pieces (Z : Interaction d) (U : ℝ) (L : ℕ) [NeZero L] : Family d L :=
  onsite d L U + Pair.core d L U + Z.term L

theorem pieces_total (Z : Interaction d) (U : ℝ) :
    total (pieces Z U L) = Z.ham U L := by
  rw [pieces,Assemble.sum_total,Assemble.sum_total,onsite_total,Assemble.core_total,
    Interaction.ham]
  abel

def finite (Z : Interaction d) (U : ℝ) (r : ℕ) : Recipe d :=
  dot d U ++ pack (Pair.coreSeries d U) 3 ++ pack Z.short (r+1) ++ pack Z.tail (r+1)

lemma fits_finite (U : ℝ) (hr : 3 ≤ r) (hs : Shapes Z.short) (ht : Shapes Z.tail) :
    BeforeCut.Fits r (finite Z U r) :=
  (((fits_dot d U (by omega : 1 ≤ r)).append
    ((pack_fits (Pair.core_shapes d U) 2).mono (by omega))).append
      (pack_fits hs r)).append (pack_fits ht r)

lemma agrees_restrict (P : Series d) : Agrees P (restrict P L) :=
  fun _ hs => ite_eq_left hs

theorem finite_eq (U : ℝ) (hs : Shapes Z.short) (ht : Shapes Z.tail)
    (hr : 3 ≤ r) (hl : r < L) (S : SetOfSites d L) :
    localTerm (finite Z U r) S = if S.card ≤ r then pieces Z U L S else 0 := by
  rw [finite,append_eq,append_eq,append_eq,dot_eq,
    pack_eq (Pair.core_shapes d U) (Pair.core_agrees U (by omega : 2 < L)) (by omega),
    pack_eq hs (agrees_restrict _) (by omega),pack_eq ht (agrees_restrict _) (by omega)]
  simp only [pieces,Interaction.term,Pi.add_apply,Nat.lt_succ_iff]
  by_cases ha : S.card ≤ r
  · simp only [ite_eq_left ha]
    by_cases hb : S.card ≤ 2
    · simp [hb,add_assoc]
    · simp [hb,Pair.core_zero (lt_of_not_ge hb),add_assoc]
  have hx (x : V d L) : ({x} : SetOfSites d L) ≠ S := by
    rintro rfl; simp at ha; omega
  simp [ha,show ¬ S.card ≤ 2 by omega,onsite,hx]

lemma local_pieces (Z : Interaction d) (U : ℝ)
    (hl : 3 ≤ L) (S : SetOfSites d L) : LocalOn S (pieces Z U L S) := by
  have h (P : Series d) : LocalOn S (restrict P L S) := by
    rw [restrict]; split
    · exact LocalOn.of_recipe _ _
    · exact .zero
  have hc : LocalOn S (Pair.core d L U S) := by
    by_cases ha : S.card < L
    · rw [Pair.core_agrees U (by omega) S ha]
      exact LocalOn.of_recipe _ _
    · rw [Pair.core_zero (by omega)]
      exact .zero
  rw [pieces,Interaction.term,Pi.add_apply,Pi.add_apply,Pi.add_apply,← dot_eq]
  exact ((LocalOn.of_recipe _ _).add hc).add ((h _).add (h _))

lemma empty_pieces (hA : Z.BoundsAt U C₀ ε L) : pieces Z U L ∅ = 0 := by
  have hc : Pair.core d L U ∅ = 0 := by
    simp [Pair.core,vZeroTerm,singletTerm]
  simp [pieces,onsite,Interaction.term,hc,hA.1.1.zero,hA.2.1.1.zero]

end ExactHubbard.Full
