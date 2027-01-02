-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EraseEntry
public import ExactHubbard.RecordedOutput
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

variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
    {α β γ δ η ξ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] [Fintype η] [DecidableEq η]
    [Fintype ξ]
    (W : Matrix (δ ⊕ η) ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ)
    (D : Spins (A ∪ B) δ ξ)
    (u : Occupation d L → Fock α) (v : Occupation d L → Fock β)

def cutRow (A D : SetOfSites d L) (u : Occupation d L → Fock α) (X : Occupation d L) :=
  entryFactor (d := d) A D X • u (restored (d := d) D X)

lemma erase_first_raw (E : SetOfSites d L) (t : Finset η × ξ) :
    firstBranch A E (raw B W w D u v t) =
      raw B W w D (cutRow A E u) v t := by
  funext X Y Z
  rw [firstBranch,erase_entry]
  simp only [raw,cutRow,map_smul,LinearMap.smul_apply,fill_smul]

lemma erase_second_raw (E : SetOfSites d L) (t : Finset η × ξ) :
    secondBranch B E (raw B W w D u v t) =
      raw B W w D u (cutRow B E v) t := by
  funext X Y Z
  rw [secondBranch,erase_entry]
  by_cases h : entryFactor (d := d) B E Y = 0
  · simp [raw,cutRow,h,Spins.fill_zero]
  simp only [raw,cutRow,restored_holes B E Y h,map_smul,LinearMap.smul_apply,fill_smul]

theorem charge_free_raw (t : Finset η × ξ) (T : Op d L) :
    chargeFree A B T (raw B W w D u v t) =
      ∑ R ∈ B.powerset, ∑ E ∈ A.powerset,
        expect T (triple A B (raw B W w D (cutRow A E u) (cutRow B R v) t)) := by
  simp only [chargeFree,erase_second_raw,erase_first_raw]

end ExactHubbard.Coherent
