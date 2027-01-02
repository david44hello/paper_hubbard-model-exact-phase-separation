-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SplitSupport
public import ExactHubbard.ExteriorRead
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

open HubbardDoping.Body HubbardDoping.Spin
variable {d : Dim} {L : ℕ} [NeZero L] {A B : SetOfSites d L}
  {α β γ δ ι κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

def Carried (A : SetOfSites d L) (u : ι → Occupation d L → Fock α) :=
  ∀ i X, ¬ X ⊆ Swap.sites A → u i X = 0

lemma separate_zero {X : Occupation d L} (h : ¬ X ⊆ Swap.sites (d := d) A) (ψ : Vec d L) :
    separate A (orderSign (Swap.sites A)) ψ X = 0 := by
  ext Y
  rw [separate_formula,ite_eq_right (fun hh => h hh.1)]
  rfl

lemma rows_carried (A : SetOfSites d L) (σ : Occupation d L → ℂ) (f : Ensemble d L)
    (cell : ↥Aᶜ → ι) (ω : ι → Label ↥Aᶜ) :
    Carried A (readout cell (rows A (orderSign (Swap.sites A)) σ f) ω) := by
  intro i X hx
  have he : rows A (orderSign (Swap.sites A)) σ f i X = 0 := by
    funext η
    rw [rows,separate_zero hx]
    by_cases hm : (i.2,η) ∈ Set.range (basis (d := d) A)
    · obtain ⟨Y,hY⟩ := hm
      rw [← hY,encode,(basis_inj A).extend_apply]
      simp
    rw [encode,Function.extend_apply' _ _ _ hm]; rfl
  unfold readout
  rw [he]
  ext Y
  change ampl cell Y ω (HubbardDoping.holeVec 0 Y) = 0
  simp [ampl,HubbardDoping.holeVec]

omit [Fintype ι] [DecidableEq ι] [DecidableEq α] in
lemma split_carried {u : ι → Occupation d L → Fock α} (hu : Carried A u) :
    Carried A (split (d := d) A u) := by
  intro i X hx
  ext Y
  simp [split,hu i.1 X hx]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
lemma pair_supported (hd : Disjoint A B)
    {u : ι → Occupation d L → Fock α} {v : κ → Occupation d L → Fock β}
    (hu : Carried A u) (hv : Carried B v)
    (W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ) (q : ι → ℤ)
    (i : ι) (j : κ) (X Y : Occupation d L) (h : ¬ (X ⊆ Swap.sites (d := d) A ∧
      Disjoint Y (Swap.sites (d := d) A))) : pair A B W w q u v i j X Y = 0 := by
  by_cases hx : X ⊆ Swap.sites (d := d) A
  · have hy : ¬ Y ⊆ Swap.sites (d := d) B := by
      intro hi
      apply h
      refine ⟨hx,Finset.disjoint_left.mpr ?_⟩
      rintro ⟨x,k⟩ hY hA
      exact Finset.disjoint_left.mp hd ((Swap.sites_mem _ _ _).mp hA) ((Swap.sites_mem _ _ _).mp (hi hY))
    simp [pair,block_raw,hv j Y hy]
  simp [pair,block_raw,hu i X hx]

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
lemma vector_zero (hd : Disjoint A B)
    {u : ι → Occupation d L → Fock α} {v : κ → Occupation d L → Fock β}
    (hu : Carried A u) (hv : Carried B v) (g : Occupation d L → ℝ)
    (W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ) (q : ι → ℤ)
    (i : ι) (j : κ) (m : Finset δ) {Z : Occupation d L} (hz : Z ≠ ∅) :
    vector A B g W w q u v (i,j,m,Z) = 0 := by
  refine cross_zero (P := Swap.sites (d := d) A)
    (F := fun X Y => pair A B W w q u v i j X Y m) ?_ g hz
  intro X Y h
  rw [pair_supported hd hu hv W w q i j X Y h]
  rfl

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
lemma vector_support
    {u : ι → Occupation d L → Fock α} {v : κ → Occupation d L → Fock β}
    (A : SetOfSites d L) (hv : Carried B v) (g : Occupation d L → ℝ)
    (W : Matrix δ ((α ⊕ β) ⊕ γ) ℂ) (w : Fock γ) (q : ι → ℤ)
    (i : ι) (j : κ) (m : Finset δ) (Z : Occupation d L)
    {X : Occupation d L} (hx : ¬ X ⊆ Swap.sites (d := d) (A ∪ B)) :
    vector A B g W w q u v (i,j,m,Z) X = 0 := by
  have h : ¬ Swap.patch (Swap.sites (d := d) A) Z X ⊆ Swap.sites (d := d) B := by
    intro hh
    apply hx
    rintro ⟨x,k⟩ ha
    rw [Swap.sites_mem]
    by_cases hi : x ∈ A
    · exact Finset.mem_union_left _ hi
    refine Finset.mem_union_right _ ((Swap.sites_mem _ _ k).mp (hh ?_))
    simp [Swap.patch_mem,Swap.sites_mem,hi,ha]
  simp [vector,wave,cross,pair,block_raw,hv j _ h]

end ExactHubbard.Coherent
