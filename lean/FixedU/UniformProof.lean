-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.PairSum
public import FixedU.FiniteWords
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
namespace Fuse
variable {d : Dim} {L n : ℕ} [NeZero L] {P Q : Shape d} {p q : Recipe d}

def proper (p : Recipe d) := ∀ sh ∈ p, good sh

def row (P : Shape d) (n : ℕ) : Recipe d → Recipe d
  | [] => []
  | Q::qs => pairs P Q n ++ row P n qs

def rows (n : ℕ) (q : Recipe d) : Recipe d → Recipe d
  | [] => []
  | P::ps => row P n q ++ rows n q ps

lemma row_eq (hp : good P) (hq : proper q) (S : SetOfSites d L)
    (hn : S.card = n) (hl : n < L) :
    localTerm (row P n q) S = bracket (localTerm [P]) (localTerm q) S := by
  have he (R : Shape d) (t : Recipe d) :
      (localTerm (R::t) : Family d L) = localTerm [R] + localTerm t :=
    funext fun _ => append_eq [R] t _
  induction q with
  | nil =>
    have hz : (localTerm ([] : Recipe d) : Family d L) = 0 := by funext T; simp [localTerm]
    rw [row,hz,bracket_zero_b]
  | cons R t ih =>
    rw [row,append_eq,one_pair hp (hq R (by simp)) S hn hl,
      ih (fun _ h => hq _ (List.mem_cons_of_mem _ h)),he R t,bracket_plus_right,Pi.add_apply]

lemma rows_eq (hp : proper p) (hq : proper q) (S : SetOfSites d L)
    (hn : S.card = n) (hl : n < L) :
    localTerm (rows n q p) S = bracket (localTerm p) (localTerm q) S := by
  have he (R : Shape d) (t : Recipe d) :
      (localTerm (R::t) : Family d L) = localTerm [R] + localTerm t :=
    funext fun _ => append_eq [R] t _
  induction p with
  | nil =>
    have hz : (localTerm ([] : Recipe d) : Family d L) = 0 := by funext T; simp [localTerm]
    rw [rows,hz,bracket_zero_a]
  | cons R t ih =>
    rw [rows,append_eq,row_eq (hp R (by simp)) hq S hn hl,
      ih (fun _ h => hp _ (List.mem_cons_of_mem _ h)),he R t,bracket_add_a,Pi.add_apply]

lemma row_grade (hp : good P) (hq : proper q) (n : ℕ) : OnGrade n (row P n q) := by
  induction q with
  | nil => simp [row,OnGrade]
  | cons R t ih =>
    intro sh h
    rw [row,List.mem_append] at h
    exact h.elim (pairs_grade hp (hq R (by simp)) n sh)
      (ih (fun _ hm => hq _ (List.mem_cons_of_mem _ hm)) sh)

lemma rows_grade (hp : proper p) (hq : proper q) (n : ℕ) : OnGrade n (rows n q p) := by
  induction p with
  | nil => simp [rows,OnGrade]
  | cons R t ih =>
    intro sh h
    rw [rows,List.mem_append] at h
    exact h.elim (row_grade (hp R (by simp)) hq n sh)
      (ih (fun _ hm => hp _ (List.mem_cons_of_mem _ hm)) sh)

lemma proper_pack {R : Series d} (hr : Shapes R) (n : ℕ) : proper (pack R n) := by
  induction n with
  | zero => simp [proper,pack]
  | succ n ih =>
    intro sh h
    rw [pack,List.mem_append] at h
    exact h.elim (ih sh) (fun hs => (hr n sh hs).2)

lemma bracket_pack {R T : Series d} (hr : Shapes R) (ht : Shapes T) {A B : Family d L}
    (ha : Agrees R A) (hb : Agrees T B) (S : SetOfSites d L) (hl : S.card < L) :
    bracket (localTerm (pack R (S.card+1))) (localTerm (pack T (S.card+1))) S =
      bracket A B S := by
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  split
  · rename_i h
    have hX : X.card < S.card+1 := Nat.lt_succ_of_le (Finset.card_le_card
      (show X ⊆ S by rw [← h.1]; exact Finset.subset_union_left))
    have hY : Y.card < S.card+1 := Nat.lt_succ_of_le (Finset.card_le_card
      (show Y ⊆ S by rw [← h.1]; exact Finset.subset_union_right))
    rw [pack_eq hr ha (show S.card+1 ≤ L from hl),pack_eq ht hb (show S.card+1 ≤ L from hl),
      ite_eq_left hX,ite_eq_left hY]
  · rfl

end Fuse

theorem closed_brackets (d : Dim) : ClosedBrackets d := by
  intro P Q hp hq
  refine ⟨fun n => Fuse.rows n (pack Q (n+1)) (pack P (n+1)),
    fun n => Fuse.rows_grade (Fuse.proper_pack hp _) (Fuse.proper_pack hq _) n,?_⟩
  intro L inst _ A B ha hb S hs
  exact (Fuse.rows_eq (Fuse.proper_pack hp _) (Fuse.proper_pack hq _) S rfl hs).trans
    (Fuse.bracket_pack hp hq ha hb S hs) |>.symm

/-- The periodic CAR rotation including the common uncut recipe and
all probe bounds. The step count and every constant precede the torus. -/
theorem uniform_rotation (d : Dim) : Uniform d :=
  uniform_of_brackets (closed_brackets d)

theorem periodic_rotation (d : Dim) : Law d := (uniform_rotation d).law

theorem rotation_law (d : Dim) : RotationLaw d := rotation (uniform_rotation d)

end BeforeCut

end FixedU
