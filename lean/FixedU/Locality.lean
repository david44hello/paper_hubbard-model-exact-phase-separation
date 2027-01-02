-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.BlockTree
public import FixedU.Contour
public import FixedU.Count
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
open Blocks

variable {d : Dim} {L : ℕ} [NeZero L]

abbrev Key (d : Dim) (L : ℕ) [NeZero L] :=
  SetOfSites d L × Fin (Fintype.card (V d L) + 1)

/-- On the full Fock space the second component depends only on the
electron count. It equals the vacancy count in the projected subspace. -/
def rawKey (S : SetOfSites d L) (X : Occupation d L) : Key d L :=
  (vacant (d := d) X \ S, ⟨Fintype.card (V d L) - X.card, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)

def holeKey (S T : SetOfSites d L) : Key d L :=
  (T \ S, ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)

def configKey (S : SetOfSites d L) (X : Occupation d L) : Key d L :=
  holeKey (d := d) S (vacant (d := d) X)

lemma keys_equal (S : SetOfSites d L) (X : Occupation d L) (hx : NoDouble X) :
    rawKey (d := d) S X = configKey (d := d) S X := by
  have hempty : doublons (d := d) X = ∅ := by
    ext x
    simp [doublons,hx x]
  have h := missing_formula (d := d) Finset.univ X
  simp only [missing,Finset.card_univ,Finset.mem_univ,Finset.filter_true,hempty,
    Finset.inter_empty,Finset.card_empty,Nat.cast_zero,sub_zero] at h
  have he : Fintype.card (V d L) = (vacant (d := d) X).card + X.card := by
    exact_mod_cast (sub_eq_iff_eq_add.mp h)
  exact Prod.ext rfl (Fin.ext (show Fintype.card (V d L) - X.card = (vacant (d := d) X).card by omega))

lemma raw_hop (S : SetOfSites d L) {a b : V d L × Fin 2}
    (ha : a.1 ∈ S) (hb : b.1 ∈ S) {X : Occupation d L} (h : a ∈ X ∧ b ∉ X) :
    rawKey (d := d) S (hopTo b a X) = rawKey (d := d) S X := by
  have hcard : (hopTo b a X).card = X.card := by
    rw [hopTo, Finset.card_insert_of_notMem (fun hx => h.2 (Finset.mem_of_mem_erase hx)),
      Finset.card_erase_add_one h.1]
  unfold rawKey
  refine Prod.ext ?_ (Fin.ext (by simp [hcard]))
  ext x
  by_cases hx : x ∈ S
  · simp [hx]
  · have hn (i : Fin 2) : (x,i) ≠ a := fun h => hx (by simpa [← h] using ha)
    have hm (i : Fin 2) : (x,i) ≠ b := fun h => hx (by simpa [← h] using hb)
    simp [vacant,hopTo,hn,hm]

def BlockLocal (S : SetOfSites d L) (A : Op d L) : Prop :=
  ∀ k ψ, A (part (rawKey (d := d) S) k ψ) = part (rawKey (d := d) S) k (A ψ)

namespace BlockLocal
variable {S : SetOfSites d L} {A B : Op d L}

theorem generator {a b : V d L × Fin 2} (ha : a.1 ∈ S) (hb : b.1 ∈ S) :
    BlockLocal (d := d) S (create a * annihilate b) := by
  intro k ψ
  ext X
  rw [part_apply (rawKey (d := d) S) k ((create a * annihilate b) ψ)]
  by_cases hab : a = b
  · subst b
    rw [create_annihilate_self_apply, create_annihilate_self_apply, part_apply]
    split_ifs <;> rfl
  rw [create_annihilate_apply hab,create_annihilate_apply hab,part_apply]
  by_cases h : a ∈ X ∧ b ∉ X
  · rw [ite_eq_left h,ite_eq_left h,raw_hop S ha hb h]
    split <;> simp
  · simp [h]

theorem add (ha : BlockLocal S A) (hb : BlockLocal S B) : BlockLocal S (A+B) := by
  intro k ψ
  rw [LinearMap.add_apply,ha k ψ,hb k ψ,LinearMap.add_apply]
  ext i
  simp only [PiLp.add_apply,part_apply]
  split <;> simp

theorem mul (ha : BlockLocal S A) (hb : BlockLocal S B) : BlockLocal S (A*B) := by
  intro k ψ
  rw [Module.End.mul_apply,hb k ψ,ha k (B ψ),Module.End.mul_apply]

theorem smul (ha : BlockLocal S A) (c : ℂ) : BlockLocal S (c • A) := by
  intro k ψ
  rw [LinearMap.smul_apply,ha k ψ,LinearMap.smul_apply]
  ext i
  simp only [PiLp.smul_apply,part_apply]
  split <;> simp

theorem zero (S : SetOfSites d L) : BlockLocal (d := d) S 0 := by
  intro k ψ
  ext i
  simp [part_apply]

theorem prod (l : List (Op d L)) (h : ∀ T ∈ l, BlockLocal S T) : BlockLocal S l.prod := by
  induction l with
  | nil => intro k ψ; simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul (ih fun b hb => h b (by simp [hb]))

theorem sum (l : List (Op d L)) (h : ∀ T ∈ l, BlockLocal S T) : BlockLocal S l.sum := by
  induction l with
  | nil => exact zero S
  | cons a l ih =>
    rw [List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

theorem realization {T : Finset (Offset d)} (x : V d L) (p : PolynomialOn d T)
    (h : T.image (place (d := d) x) = S) : BlockLocal (d := d) S (realize (d := d) x p) := by
  unfold realize
  dsimp only
  apply sum
  intro a ha
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
  apply smul
  apply prod
  intro b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
  apply generator
  · rw [← h]; exact Finset.mem_image_of_mem _ i.1.1.property
  · rw [← h]; exact Finset.mem_image_of_mem _ i.2.1.property

theorem of_recipe (S : SetOfSites d L) (P : Recipe d) : BlockLocal (d := d) S (localTerm P S) := by
  unfold localTerm
  apply sum
  intro a ha
  obtain ⟨sh,_,rfl⟩ := List.mem_map.mp ha
  generalize (Finset.univ : Finset (V d L)) = F
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero S
  | @insert x F hnot ih =>
    rw [Finset.sum_insert hnot]
    apply add _ ih
    split
    · exact realization x sh.words (by assumption)
    · exact zero S

end BlockLocal

end FixedU
