-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Fuse
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut.Fuse
variable {d : Dim} {L n : ℕ} [NeZero L] {P Q : Shape d}

def atSite (P Q : Shape d) (x y : V d L) (S : SetOfSites d L) :=
  let X := realize (d := d) x P.words
  let Y := realize (d := d) y Q.words
  if footprint P x ∪ footprint Q y = S ∧ (footprint P x ∩ footprint Q y).Nonempty
    then X*Y - Y*X else 0

lemma pair_sum (hp : good P) (hq : good Q) (x : V d L) (S : SetOfSites d L)
    (hn : S.card = n) (hl : n < L) :
    (∑ a ∈ grading P Q n, if footprint (bond P Q a) x = S then
        realize (d := d) x (bond P Q a).words else 0) =
      ∑ y : V d L, atSite P Q x y S := by
  unfold atSite
  dsimp only
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => place (d := d) x a) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp ha
    rw [footprint_pair] at h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2,nonempty (Finset.mem_filter.mp h1).1 x⟩
  · intro a ha b hb he
    exact unique (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hp hq hl he
  · intro y hy
    obtain ⟨he,hne⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨a,ha,he'⟩ := relative hp hq hne (by rw [he,hn];exact hl)
    rw [he,hn] at ha
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,by rw [footprint_pair,he',he]⟩,he'⟩
  · intro a _
    exact realize_pair P Q a x

lemma list_map_sum {α M : Type} [DecidableEq α] [AddCommMonoid M] (s : Finset α) (f : α → M) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  simp

lemma pair_term (hp : good P) (hq : good Q) (S : SetOfSites d L)
    (hn : S.card = n) (hl : n < L) :
    localTerm (pairs P Q n) S = ∑ x : V d L, ∑ y : V d L, atSite P Q x y S := by
  rw [pairs,localTerm,List.map_map,list_map_sum]
  simp only [Function.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => pair_sum hp hq x S hn hl

def single (P : Shape d) (x : V d L) : Family d L :=
  fun S => if footprint P x = S then realize (d := d) x P.words else 0

lemma single_bracket (P Q : Shape d) (x y : V d L) (S : SetOfSites d L) :
    bracket (single P x) (single Q y) S = atSite P Q x y S := by
  rw [bracket,Finset.sum_eq_single (footprint P x)]
  · rw [Finset.sum_eq_single (footprint Q y)]
    · simp only [single,ite_true,atSite]
    · intro F _ hf
      simp [single,Ne.symm hf]
    · simp
  · intro T _ ht
    refine Finset.sum_eq_zero fun F _ => ?_
    simp [single,Ne.symm ht]
  · simp

lemma bracket_zero_a (A : Family d L) : bracket 0 A = 0 := by
  funext S; simp [bracket]

lemma bracket_zero_b (A : Family d L) : bracket A 0 = 0 := by
  funext S; simp [bracket]

lemma bracket_add_a (A B C : Family d L) :
    bracket (A+B) C = bracket A C + bracket B C := by
  rw [skew,bracket_plus_right,neg_add,← skew,← skew]

lemma bracket_sums {ι : Type} (s : Finset ι) (f : ι → Family d L) (A : Family d L) :
    bracket (∑ i ∈ s, f i) A = ∑ i ∈ s, bracket (f i) A ∧
    bracket A (∑ i ∈ s, f i) = ∑ i ∈ s, bracket A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracket_zero_a,bracket_zero_b]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha,bracket_add_a,bracket_plus_right,ih.1,ih.2,and_self]

lemma one_pair (hp : good P) (hq : good Q) (S : SetOfSites d L)
    (hn : S.card = n) (hl : n < L) :
    localTerm (pairs P Q n) S = bracket (localTerm [P]) (localTerm [Q]) S := by
  have he (R : Shape d) : (localTerm [R] : Family d L) = ∑ x, single R x := by
    funext T
    rw [Finset.sum_apply,localTerm,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rfl
  rw [he,he,(bracket_sums _ _ _).1,Finset.sum_apply,pair_term hp hq S hn hl]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(bracket_sums _ _ _).2,Finset.sum_apply]
  exact Finset.sum_congr rfl fun y _ => (single_bracket P Q x y S).symm

end BeforeCut.Fuse

end FixedU
