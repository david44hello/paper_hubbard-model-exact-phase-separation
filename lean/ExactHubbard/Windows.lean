-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.BlockSums
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {i j : ℕ} {a : V d L} {U b w : ℝ} {X : Occupation d L}

lemma margin_mono (hb : 0 < b) (hij : i ≤ j) : margin b i ≤ margin b j := by
  unfold margin
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) _) hb.le

lemma margin_range (hb : 0 < b) (i : ℕ) : b ≤ margin b i ∧ margin b i ≤ 2*b := by
  rw [margin]
  constructor
  · exact le_mul_of_one_le_left hb.le
      (by linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := i)])
  · exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hb.le

lemma prior_gap (hb : 0 < b) (i : ℕ) :
    0 < gap b i ∧ 0 ≤ prior b i ∧ prior b i + gap b i ≤ mid b i ∧
    mid b i + gap b i ≤ margin b i := by
  have hg : 0 < gap b i := by unfold gap; positivity
  have hp : 0 ≤ prior b i := by
    unfold prior; split
    · positivity
    · exact hb.le.trans (margin_range hb _).1
  have h : prior b i + 2*gap b i ≤ margin b i := by
    cases i with
    | zero => norm_num [prior,gap,margin]; linarith
    | succ i =>
      simp only [prior, Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,margin,gap,pow_succ]
      linarith only [show 0 ≤ (1/2:ℝ)^i*b by positivity]
  exact ⟨hg,hp,by unfold mid; linarith,by unfold mid; linarith⟩

def lo (w : ℝ) (s : G.Record) (x : V d L) := if G.kind s x = .full then 1-w else -(w/6)
def hiField (w : ℝ) (s : G.Record) (x : V d L) := if G.kind s x = .full then 2+w else w/6
def mixCost (U : ℝ) (s : G.Record) (X : Occupation d L) (x : V d L) :=
  if G.kind s x = .low then 1 + |G.u U X 0 x| else 0

def sandwich (U w : ℝ) (s : G.Record) (X : Occupation d L) (i : ℕ) (a : V d L) : Prop :=
  (∑ x ∈ G.baseSet i a, G.lo w s x) ≤
    (∑ x ∈ G.baseSet i a, (G.u U X 0 x + G.mixCost U s X x)) ∧
  (∑ x ∈ G.baseSet i a, (G.u U X 0 x - G.mixCost U s X x)) ≤
    (∑ x ∈ G.baseSet i a, G.hiField w s x)

lemma tip_bound (hs : G.reached s) (hx : G.Fits b U s X) (hu : 0 < U) (hw : 0 ≤ w)
    (h : margin b i ≤ w) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hp : G.tag s i a ≠ .none) (hn : ¬ G.expanded s i a) :
    G.sandwich U w s X i a := by
  have hk := fun x h => G.inherited_kind hs hi ha (x := x) h hp hn
  have hf := hx i hi a ha
  by_cases he : markKind (G.tag s i a) = .low
  · constructor
    · refine Finset.sum_le_sum fun x hxa => ?_
      simp only [lo,mixCost,hk x hxa,he,reduceCtorEq,ite_false,ite_true]
      linarith only [hw,neg_le_abs (G.u U X 0 x)]
    · refine Finset.sum_le_sum fun x hxa => ?_
      simp only [hiField,mixCost,hk x hxa,he,reduceCtorEq,ite_false,ite_true]
      linarith only [hw,le_abs_self (G.u U X 0 x)]
  have ht : G.tag s i a = .full ∨ G.tag s i a = .low := by
    unfold markKind at he
    split_ifs at he <;> simp_all
  have hcast := Nat.cast_nonneg (α := ℝ) (G.baseSet i a).card
  have bounds (l r : ℝ) (hl : ∀ x ∈ G.baseSet i a, G.lo w s x = l)
      (hr : ∀ x ∈ G.baseSet i a, G.hiField w s x = r)
      (hl' : l ≤ G.u U X i a) (hr' : G.u U X i a ≤ r) : G.sandwich U w s X i a := by
    have hz : ∑ x ∈ G.baseSet i a, G.mixCost U s X x = 0 :=
      Finset.sum_eq_zero fun x hm => by simp [mixCost,hk x hm,he]
    rw [sandwich,Finset.sum_add_distrib,Finset.sum_sub_distrib,hz,add_zero,sub_zero,
      G.block_sum hu X hi ha,Finset.sum_congr rfl hl,Finset.sum_congr rfl hr,
      Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left hl' hcast,mul_le_mul_of_nonneg_left hr' hcast⟩
  rcases ht with ht|ht
  · simp only [ht] at hf
    exact bounds (1-w) (2+w) (fun x hm => by simp [lo,hk x hm,ht,markKind])
      (fun x hm => by simp [hiField,hk x hm,ht,markKind]) (by linarith [hf.1]) (by linarith [hf.2])
  · simp only [ht] at hf
    have ht' := abs_le.mp hf
    exact bounds (-(w/6)) (w/6) (fun x hm => by simp [lo,hk x hm,ht,markKind])
      (fun x hm => by simp [hiField,hk x hm,ht,markKind]) (by linarith [ht'.1]) (by linarith [ht'.2])

end ExactHubbard.Layout
