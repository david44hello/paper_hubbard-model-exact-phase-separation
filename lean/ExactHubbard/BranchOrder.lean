-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BlockRemoval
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

open Restore
variable {d : Dim} {L : ℕ} [NeZero L] {A B D : SetOfSites d L}

lemma subset_entry (A D : SetOfSites d L) (f : Vec d L) (X : Occupation d L) :
    subsetVector (d := d) A D f X = if A ∩ FixedU.doublons (d := d) X = D then f X else 0 := by
  simp only [subsetVector,weighted,WithLp.ofLp_toLp]
  split <;> simp

lemma inner_pairs (h : B ⊆ A) (X : Occupation d L) :
    B ∩ FixedU.doublons (d := d) (X ∩ Swap.sites A) = B ∩ FixedU.doublons (d := d) X := by
  ext x
  by_cases hx : x ∈ B
  · simp [FixedU.doublons,Swap.sites_mem,h hx,hx]
  simp [hx]

lemma outer_pairs (h : Disjoint A B) (X : Occupation d L) :
    B ∩ FixedU.doublons (d := d) (X \ Swap.sites A) = B ∩ FixedU.doublons (d := d) X := by
  ext x
  by_cases hx : x ∈ B
  · simp [FixedU.doublons,Swap.sites_mem,Finset.disjoint_right.mp h hx,hx]
  simp [hx]

def downs (D : SetOfSites d L) := D.toList.map fun x => (x,(1:Fin 2))

lemma down_eq (D : SetOfSites d L) :
    removeList (d := d) D.toList = eraseModes (downs (d := d) D) := by
  simp [removeList,eraseModes,downs,Function.comp_def]

lemma erase_left (h : B ⊆ A) (hd : D ⊆ B) (F : Occupation d L → Occupation d L → ℂ) :
    erase (d := d) B D (sew (Swap.sites A) F) =
      sew (Swap.sites (d := d) A) (fun X Y =>
        erase (d := d) B D (WithLp.toLp 2 fun Z => F Z Y) X) := by
  have hn : ∀ a ∈ downs (d := d) D, a ∈ Swap.sites (d := d) A := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (Swap.sites_mem A _ _).mpr (h (hd (Finset.mem_toList.mp hx)))
  have he : subsetVector (d := d) B D (sew (Swap.sites A) F) =
      sew (Swap.sites (d := d) A) (fun X Y =>
        subsetVector (d := d) B D (WithLp.toLp 2 fun Z => F Z Y) X) := by
    ext X
    simp only [subset_entry,sew,vacuum_cross,inner_pairs h]
    split <;> simp
  rw [erase,he,down_eq,sew_left_many _ hn]
  simp only [erase,down_eq]

/-- The second record may specify an arbitrary subset of the
complement. Its phase no longer depends on either interior state. -/
theorem erase_right (h : Disjoint A B) (hd : D ⊆ B) (q : ℤ)
    (F : Occupation d L → Occupation d L → ℂ) :
    erase (d := d) B D (sew (Swap.sites A) (fun X Y =>
      phase ((q + signed (d := d) A X) * pairsAt (d := d) B Y) * F X Y)) =
      phase ((q + A.card) * D.card) • sew (Swap.sites (d := d) A)
        (fun X Y => erase (d := d) B D (WithLp.toLp 2 (F X)) Y) := by
  have hn : ∀ a ∈ downs (d := d) D, a ∉ Swap.sites (d := d) A := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    rw [Swap.sites_mem]
    exact Finset.disjoint_right.mp h (hd (Finset.mem_toList.mp hx))
  let G (X Y : Occupation d L) := subsetVector (d := d) B D (WithLp.toLp 2 (F X)) Y
  have he : subsetVector (d := d) B D (sew (Swap.sites A) (fun X Y =>
      phase ((q + signed (d := d) A X) * pairsAt (d := d) B Y) * F X Y)) =
      sew (Swap.sites (d := d) A) (fun X Y =>
        phase ((q + signed (d := d) A X) * (downs (d := d) D).length) * G X Y) := by
    ext X
    simp only [G,subset_entry,sew,vacuum_cross,pairsAt,outer_pairs h,downs,
      List.length_map,Finset.length_toList]
    split
    · rename_i hx; rw [hx]
    simp
  rw [erase,he,down_eq,block_removal A q _ hn G]
  simp only [erase,down_eq,downs,List.length_map,Finset.length_toList]
  rfl

end ExactHubbard.Coherent
