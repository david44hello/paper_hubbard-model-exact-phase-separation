-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ElectronJoin
public import WeakExchange.JointStateCore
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P X Y : Finset ι} {a : ι}

def orderSign (P : Finset ι) := pairGauge (stdSign ι) (Swap.separate P)

lemma canonical_order {d : Dim} {L : ℕ} [NeZero L] (A : SetOfSites d L) :
    ExactHubbard.Coherent.Order A (orderSign (Swap.sites A)) :=
  ⟨pairGauge_sq _ _,fun _ _ _ hb ha => pairGauge_hopAmp _ _ hb ha⟩

lemma order_sq (P X : Finset ι) : orderSign P X * orderSign P X = 1 :=
  pairGauge_sq _ _ _

lemma order_pure (h : X ⊆ P ∨ Disjoint X P) :
    orderSign P X = orderSign P ∅ := by
  induction X using Finset.induction_on with
  | empty => rfl
  | @insert a X ha ih =>
    have hh : X ⊆ P ∨ Disjoint X P := h.imp (fun he => (Finset.insert_subset_iff.mp he).2)
      (fun he => (Finset.disjoint_insert_left.mp he).2)
    unfold orderSign at *
    rw [pairGauge_insert _ _ ha,ih hh]
    suffices he : ∏ k ∈ X, (stdSign ι).sgn k a * (Swap.separate P).sgn k a = 1 by rw [he,mul_one]
    apply Finset.prod_eq_one
    intro k hk
    rcases h with h|h
    · have hx := (Finset.insert_subset_iff.mp h).1
      have hy := (Finset.insert_subset_iff.mp h).2 hk
      simp [Swap.separate,hx,hy,(stdSign ι).sq_one]
    have hx := (Finset.disjoint_insert_left.mp h).1
    have hy := Finset.disjoint_left.mp (Finset.disjoint_insert_left.mp h).2 hk
    simp [Swap.separate,hx,hy,(stdSign ι).sq_one]

lemma vacuum_cross (P : Finset ι) (F : Finset ι → Finset ι → ℂ) (X : Finset ι) :
    cross P (orderSign P) F ∅ X = (orderSign P X:ℂ) * F (X ∩ P) (X \ P) := by
  have h₁ : Swap.patch P X ∅ = X ∩ P := by simp [Swap.patch]
  have h₂ : Swap.patch P ∅ X = X \ P := by simp [Swap.patch]
  have hs := order_pure (P := P) (X := X ∩ P) (Or.inl Finset.inter_subset_right)
  have hd := order_pure (P := P) (X := X \ P) (Or.inr Finset.sdiff_disjoint)
  simp only [cross,WithLp.ofLp_toLp,h₁,h₂,hs,hd]
  rw [mul_assoc (orderSign P X:ℂ),← Complex.ofReal_mul,order_sq,Complex.ofReal_one,mul_one]

lemma order_insert (P : Finset ι) (ha : a ∉ X) :
    jwSign a X * orderSign P (insert a X) =
      orderSign P X * ∏ k ∈ X, (Swap.separate P).sgn k a := by
  unfold orderSign
  rw [pairGauge_insert _ _ ha,Finset.prod_mul_distrib,← jwSign_eq_prod_stdSign]
  linear_combination (pairGauge (stdSign ι) (Swap.separate P) X * ∏ k ∈ X, (Swap.separate P).sgn k a) * jwSign_mul_self a X

lemma order_left (h : a ∈ P) (ha : a ∉ X) :
    jwSign a X * orderSign P (insert a X) = orderSign P X * jwSign a (X ∩ P) := by
  rw [order_insert P ha,jwSign_eq_prod_stdSign]
  congr 1
  have he : X ∩ P = X.filter (· ∈ P) := by rw [Finset.filter_mem_eq_inter]
  rw [he,Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Swap.separate,h]

lemma order_right (h : a ∉ P) (ha : a ∉ X) :
    jwSign a X * orderSign P (insert a X) =
      orderSign P X * ((-1:ℝ)^(X ∩ P).card * jwSign a (X \ P)) := by
  rw [order_insert P ha,jwSign_eq_prod_stdSign]
  congr 1
  rw [← Finset.prod_const,show X ∩ P = X.filter (· ∈ P) by rw [Finset.filter_mem_eq_inter],
    show X \ P = X.filter (· ∉ P) by ext; simp,
    Finset.prod_filter,Finset.prod_filter,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ P <;> simp [Swap.separate,h,hi]

end ExactHubbard.Coherent
