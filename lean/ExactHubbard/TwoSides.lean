-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ShareBounds
public import FixedU.ProjectorLocal
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Join
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U C₀ ε : ℝ} {Z : Interaction d}

lemma local_empty {x : V d L} {S : SetOfSites d L} (hx : x ∈ S) :
    LocalOn S (emptyOp x) :=
  .mul (.sub .one (.gen hx hx)) (.sub .one (.gen hx hx))

lemma local_double {x : V d L} {S : SetOfSites d L} (hx : x ∈ S) :
    LocalOn S (doubleOp x) := .mul (.gen hx hx) (.gen hx hx)

lemma local_bond (x y : V d L) (U : ℝ) :
    LocalOn ({x,y} : SetOfSites d L) (bondEnergy U x y) := by
  have hx : x ∈ ({x,y} : SetOfSites d L) := by simp
  have hy : y ∈ ({x,y} : SetOfSites d L) := by simp
  have hh : LocalOn ({x,y} : SetOfSites d L) (bondHopD x y) :=
    .pinch (.neg (.finset_sum _ _ fun _ _ => .add (.gen hx hy) (.gen hy hx)))
  exact .sub (.add (.add hh (local_empty hx)) (local_empty hy))
    (.smul _ (LocalOn.singletOp_mem hx hy))

lemma local_term (Z : Interaction d) (S : SetOfSites d L) : LocalOn S (Z.term L S) := by
  have h (P : Series d) : LocalOn S (restrict P L S) := by
    rw [restrict]
    split
    · exact .of_recipe _ _
    · exact .zero
  exact (h _).add (h _)

def Same (A : SetOfSites d L) (F f : Ensemble d L) :=
  ∀ S ⊆ A, ∀ T : Op d L, LocalOn S T → F.avg T = f.avg T

namespace Same
variable {A : SetOfSites d L} {F f : Ensemble d L}

lemma counts (h : Same A F f) {x : V d L} (hx : x ∈ A) : count F x = count f x :=
  h A (Finset.Subset.refl _) _ ((local_empty hx).add (local_double hx))

lemma energy (h : Same A F f) (Z : Interaction d) (U a₀ μ : ℝ)
    {κ κ' : V d L → ℝ} (hk : ∀ x ∈ A, κ x = κ' x) :
    F.energy Z U a₀ μ A κ = f.energy Z U a₀ μ A κ' := by
  rw [regional,regional]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [atom,atom,h A (Finset.Subset.refl _) _ (local_double hx),
      h A (Finset.Subset.refl _) _ (local_empty hx),hk x hx]
  · refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hs : ({x,y} : SetOfSites d L) ⊆ A :=
      Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    rw [link,link,h _ hs _ (local_bond x y U)]
  · refine Finset.sum_congr rfl fun S hs => ?_
    rw [internal,internal,h _ (Finset.mem_powerset.mp hs) _ (local_term Z S)]

end Same

lemma clean_splice (hu : 0 < U) (A : SetOfSites d L) (f g : Ensemble d L) :
    ∃ Ξ : Ensemble d L, Clean Ξ A ∧ Same A Ξ ((clear A hu).applyTo f) ∧
      Same Aᶜ Ξ ((clear A hu).applyTo g) := by
  obtain ⟨Ξ,hf,hg⟩ := Leaf.splice_ensemble A ((clear A hu).applyTo f) ((clear A hu).applyTo g)
  refine ⟨Ξ,?_,hf,hg⟩
  intro x hx
  by_cases h : x ∈ A
  · exact (Same.counts hf h).trans (clean_clear hu A f x hx)
  · exact (Same.counts hg (Finset.mem_compl.mpr h)).trans (clean_clear hu A g x hx)

end ExactHubbard.Join
