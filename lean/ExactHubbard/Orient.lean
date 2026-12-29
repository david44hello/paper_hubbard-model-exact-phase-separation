-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.FermionOrder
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

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y P : Finset ι}

/-- Normalize at the empty configuration. -/
def orient (s : SignRule ι) (X : Finset ι) : ℝ :=
  pairGauge s (stdSign ι) ∅ * pairGauge s (stdSign ι) X

lemma orient_sq (s : SignRule ι) (X : Finset ι) : orient s X * orient s X = 1 := by
  rw [orient,mul_mul_mul_comm,pairGauge_sq,pairGauge_sq,mul_one]

lemma orient_insert (s : SignRule ι) {a : ι} (ha : a ∉ X) :
    orient s (insert a X) = orient s X * ∏ k ∈ X, s.sgn k a * (stdSign ι).sgn k a := by
  rw [orient,orient,pairGauge_insert _ _ ha,mul_assoc]

lemma orient_equal {s t : SignRule ι} (h : ∀ x ∈ X, ∀ y ∈ X, s.sgn x y = t.sgn x y) :
    orient s X = orient t X := by
  induction X using Finset.induction_on with
  | empty => simp only [orient,pairGauge_sq]
  | @insert a X ha ih =>
    rw [orient_insert s ha,orient_insert t ha,
      ih (fun x hx y hy => h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy))]
    congr 1
    exact Finset.prod_congr rfl fun x hx => by
      rw [h x (Finset.mem_insert_of_mem hx) a (Finset.mem_insert_self _ _)]

lemma orient_join (s : SignRule ι) (hx : X ⊆ P) (hy : Disjoint Y P)
    (hc : ∀ y ∈ Y, ∀ x ∈ X, s.sgn y x = 1) :
    orient s (X ∪ Y) * orderSign P (X ∪ Y) = orderSign P ∅ * (orient s X * orient s Y) := by
  induction X using Finset.induction_on with
  | empty =>
    rw [Finset.empty_union,order_pure (Or.inr hy),show orient s ∅ = 1 from pairGauge_sq _ _ _]
    ring
  | @insert a X ha ih =>
    obtain ⟨haP,hxP⟩ := Finset.insert_subset_iff.mp hx
    have hn : a ∉ X ∪ Y := by
      simp [ha,Finset.disjoint_right.mp hy haP]
    have hs := ih hxP (fun y h y' hy' => hc y h y' (Finset.mem_insert_of_mem hy'))
    have hprod : (∏ k ∈ X ∪ Y, s.sgn k a * (stdSign ι).sgn k a) *
        (∏ k ∈ X ∪ Y, (stdSign ι).sgn k a * (Swap.separate P).sgn k a) =
        ∏ k ∈ X, s.sgn k a * (stdSign ι).sgn k a := by
      rw [← Finset.prod_mul_distrib,Finset.prod_union (hy.symm.mono_left hxP)]
      have hh : ∀ k, (s.sgn k a * (stdSign ι).sgn k a) *
          ((stdSign ι).sgn k a * (Swap.separate P).sgn k a) =
          s.sgn k a * (Swap.separate P).sgn k a := by
        intro k
        rw [mul_assoc,← mul_assoc ((stdSign ι).sgn k a),(stdSign ι).sq_one,one_mul]
      simp_rw [hh]
      have hz : (∏ k ∈ Y, s.sgn k a * (Swap.separate P).sgn k a) = 1 :=
        Finset.prod_eq_one fun k hk => by
          simp [hc k hk a (Finset.mem_insert_self _ _),Swap.separate,
            Finset.disjoint_left.mp hy hk,haP]
      rw [hz,mul_one]
      exact Finset.prod_congr rfl fun k hk => by simp [Swap.separate,hxP hk,haP]
    rw [Finset.insert_union,orient_insert s hn,orient_insert s ha]
    unfold orderSign at hs ⊢
    rw [pairGauge_insert _ _ hn,mul_mul_mul_comm,hs,hprod]
    ring

end ExactHubbard.Coherent
