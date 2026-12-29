-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.CrossBond
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardCoexistence.Phys
namespace BeforeCut
variable {d : Dim} {L : ℕ} [NeZero L] {S T : SetOfSites d L}

/-- The unordered nearest-neighbor supports, before summing over the torus. -/
def IsBond (S : SetOfSites d L) :=
  ∃ x y : V d L, (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S

omit [NeZero L] in
lemma card_bond (h : IsBond S) : S.card = 2 := by
  obtain ⟨x,y,ha,rfl⟩ := h
  simp [ha.ne]

lemma plus_zero (h : ¬IsBond S) : plus S = 0 := by
  have hx (x y : V d L) : ¬((torusGraph d.toNat L).Adj x y ∧
      ({x,y} : SetOfSites d L) = S) := fun h' => h ⟨x,y,h'⟩
  simp [plus,hops,hx]

lemma minus_zero (h : ¬IsBond S) : minus S = 0 := by
  simp [minus,plus_zero h]

omit [NeZero L] in
lemma bond_sub (hs : S.card ≤ 2) (ht : T ∈ S.powerset) (hne : T ≠ S) : ¬IsBond T := by
  intro h
  exact hne (Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp ht)
    (hs.trans_eq (card_bond h).symm))

lemma small_bracket (hs : S.card ≤ 2) :
    bracket plus minus S = plus S * minus S - minus S * plus S := by
  rw [bracket_local,Finset.sum_eq_single S]
  · rw [Finset.sum_eq_single S]
    · rcases S.eq_empty_or_nonempty with h|h
      · have hz : ¬IsBond S := by intro h'; simpa [h] using card_bond h'
        simp [plus_zero hz]
      · simp [h]
    · intro T ht hne
      simp [minus_zero (bond_sub hs ht hne)]
    · simp
  · intro T ht hne
    exact Finset.sum_eq_zero fun F _ => by simp [plus_zero (bond_sub hs ht hne)]
  · simp

def singletTerm (S : SetOfSites d L) : Op d L :=
  ∑ x ∈ S, ∑ y ∈ S,
    if (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S then
      singletOp x y else 0

lemma singletTerm_zero (h : ¬IsBond S) : singletTerm S = 0 := by
  have hx (x y : V d L) : ¬((torusGraph d.toNat L).Adj x y ∧
      ({x,y} : SetOfSites d L) = S) := fun h' => h ⟨x,y,h'⟩
  simp [singletTerm,hx]

lemma singletTerm_bond {x y : V d L} (ha : (torusGraph d.toNat L).Adj x y) :
    singletTerm (d := d) {x,y} = singletOp x y + singletOp y x := by
  have swap : ({y,x} : SetOfSites d L) = {x,y} := Finset.pair_comm _ _
  unfold singletTerm
  simp only [Finset.sum_insert (by simp [ha.ne] : x ∉ ({y} : SetOfSites d L)),
    Finset.sum_singleton,ha,ha.symm,SimpleGraph.irrefl,false_and,swap,true_and,ite_false,ite_true,
    zero_add,add_zero]

lemma singletTerm_total (d : Dim) (L : ℕ) [NeZero L] :
    total (singletTerm : Family d L) =
      ∑ x : V d L, ∑ y : V d L, if (torusGraph d.toNat L).Adj x y then singletOp x y else 0 := by
  have he (S : SetOfSites d L) : singletTerm S =
      ∑ x : V d L, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S then
          singletOp x y else 0 := by
    unfold singletTerm
    refine Eq.trans (b := ∑ x ∈ S, ∑ y : V d L,
        if (torusGraph d.toNat L).Adj x y ∧ ({x,y} : SetOfSites d L) = S then
          singletOp x y else 0) ?_ ?_
    · refine Finset.sum_congr rfl fun x _ =>
        Finset.sum_subset (Finset.subset_univ S) fun y _ hy => ?_
      exact ite_eq_right fun h => hy (by rw [← h.2]; simp)
    · refine Finset.sum_subset (Finset.subset_univ S) fun x _ hx => ?_
      refine Finset.sum_eq_zero fun y _ => ite_eq_right fun h => hx ?_
      rw [← h.2]; simp
  unfold total
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases ha : (torusGraph d.toNat L).Adj x y <;> simp [ha]

end BeforeCut

end FixedU
