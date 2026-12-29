-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarEnergy
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

namespace PlanarCost
open MeasureTheory
open WeakExchange WeakExchange.Absorb WeakExchange.Outside CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open HubbardDoping.Body HubbardDoping.Spin
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
variable {L : ℕ} [NeZero L]


variable {B : Region .d2 L} {f : CWave .d2 L} {p l : ℕ} [NeZero p]

lemma raw_zero_at (hf : occupation .d2 B f = 0)
    (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    {x : Sites .d2 L} (hx : x ∈ B) (i : Fin 2) :
    (partRawPair P f ω).Γ (x,i) (x,i) = 0 := by
  have hh (η : TJConf (Sites .d2 L)) (ha : ¬ x ∉ holes η) : f η = 0 := by
    have hz : ((holes η ∩ B).card:ℝ) * ‖f η‖^2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).mp hf η (Finset.mem_univ _)
    have hpos : 0 < ((holes η ∩ B).card:ℝ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨x,Finset.mem_inter.mpr ⟨not_not.mp ha,hx⟩⟩)
    simpa using (mul_eq_zero.mp hz).resolve_left hpos.ne'
  have hv (Y : Region .d2 L) : partNormOneHoleAmp P f ω Y x = 0 := by
    have hv' : partLabelAmp P f ω (insert x Y) = 0 :=
      partLabelAmp_eq_zero_of_holes (Q := fun A => x ∉ A) hh P ω (by simp)
    simp [partNormOneHoleAmp,amp]
    exact fun _ _ => Or.inr (Or.inr hv')
  rw [partRawPair_Γ,partRawDensityMatrix,Matrix.of_apply]
  simp [hv]

lemma restricted_trace (hf : occupation .d2 B f = 0)
    (P : PartDraw .d2 L p l) (ω : CellIndex .d2 p → Label (Sites .d2 L))
    (Y Ω : Region .d2 L) (ϕ : Sites .d2 L → ℝ) (hϕ : ∀ x, ϕ x ∈ Set.Icc (0:ℝ) 1) :
    let a := Absorb.scalePair (partRawPair P f ω) ϕ hϕ
    a.localTrace (Y \ (Ω ∩ Bᶜ)) = a.localTrace (Y \ Ω) := by
  intro a
  change (Outside.scalePair (partRawPair P f ω) ϕ hϕ).localTrace _ =
    (Outside.scalePair (partRawPair P f ω) ϕ hϕ).localTrace _
  rw [Outside.scalePair_localTrace,Outside.scalePair_localTrace]
  symm
  apply Finset.sum_subset
  · exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.inter_subset_left
  intro x hx hn
  have hxB : x ∈ B := by
    simp only [Finset.mem_sdiff,Finset.mem_inter,Finset.mem_compl] at hx hn
    tauto
  simp only [raw_zero_at hf P ω hxB,Complex.zero_re,Finset.sum_const_zero,mul_zero]

end PlanarCost

end ExactHubbard.Coherent
