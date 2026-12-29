-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Sample
public import ExactHubbard.EraseSeparate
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

open HubbardCoexistence.Phys.Measurement Reading MeasureTheory
open HubbardDoping.Body HubbardDoping.Spin
variable {d : Dim} {L : ℕ} [NeZero L] {A : Region d L}
    {τ : ℝ} {P : Finset (Region d L)} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hτ : 0 < τ) (hp : (P : Set (Region d L)).PairwiseDisjoint id) (ha : ∀ D ∈ P, D ⊆ Aᶜ)

variable (A) (col : V d L → Bool) (t : ℝ) (f : Ensemble d L)
    (cell : ↥Aᶜ → ι) (ω : ReadSpace A τ P ι)

def physicalRead (ω : ReadSpace A τ P ι) :=
  instrument cell (outerRows A col t f) ω

lemma carried_read : Carried A (physicalRead A col t f cell ω) := by
  intro i X h
  have he : outerRows A col t f i X = 0 := by
    funext b
    simp only [outerRows,ordered,separate_zero h,PiLp.zero_apply,mul_zero,Pi.zero_apply]
  change spinRead cell ω.2 (readExterior A ω.1 (outerRows A col t f i X)) = 0
  rw [he,map_zero,map_zero]

include hp ha in
lemma sampled_both (i : FullIdx A f) :
    localRows A (interiorSign (d := d) col t A) (physicalRead A col t f cell ω) i =
      sample cell ω (recordedAmp A col t f i) := by
  funext a
  rw [sample_fiber hp ha]
  let X := occupy (d := d) A a
  let U := outerRows A col t f i.1 (restored i.2.val X)
  let c := (interiorSign (d := d) col t A a:ℂ)
  let p := entryFactor (d := d) A i.2.val X
  have hh : (fun b => (regionGauge A (splice A a b):ℂ) *
      recordedAmp A col t f i (splice A a b)) = c • p • U :=
    funext fun b => (outer_identify A col t f i a b).symm
  rw [hh,map_smul,map_smul,map_smul,map_smul]
  rfl

abbrev Counts (A : Region d L) := ↥(charges (d := d) A ↥Aᶜ)
abbrev InputIdx (A : Region d L) (f : Ensemble d L) :=
  (OuterIdx A f × Counts A) × ↥A.powerset

def recordedSector (i : InputIdx A f) :=
  countSlice (d := d) (i.1.2.val + i.2.val.card) (recordedAmp A col t f (i.1.1,i.2))

include hp ha in
theorem sampled_sector (i : InputIdx A f) :
    localRows A (interiorSign (d := d) col t A)
      (split (d := d) A (physicalRead A col t f cell ω)) i =
      sample cell ω (recordedSector A col t f i) := by
  funext a
  ext Y
  rw [recordedSector,sample_count,← sampled_both A hp ha]
  simp only [localRows,PiLp.smul_apply,smul_eq_mul,cut_sector,occupy_holes,mul_ite,mul_zero]

end ExactHubbard.Coherent
