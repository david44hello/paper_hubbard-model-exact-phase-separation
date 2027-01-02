-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Nesting
public import WeakExchange.Crowding
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {X : Occupation d L} {U : ℝ}

lemma kind_mem (s : G.Record) (a : V d L) :
    G.kind s a = .full ∨ G.kind s a = .void ∨ G.kind s a = .low := by
  unfold kind; split_ifs <;> simp

lemma pay_nonneg (U : ℝ) (s : G.Record) (X : Occupation d L) (A : SetOfSites d L) :
    0 ≤ G.pay U s X A := by
  unfold pay
  apply add_nonneg
  · exact Finset.sum_nonneg fun _ _ => by split <;> positivity
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

lemma pay_mono (U : ℝ) (s : G.Record) (X : Occupation d L)
    {A B : SetOfSites d L} (h : A ⊆ B) : G.pay U s X A ≤ G.pay U s X B := by
  unfold pay
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by split <;> positivity
  · refine (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Finset.sum_nonneg fun _ _ => ?_)
    all_goals split <;> positivity

lemma contour_size (U : ℝ) (s : G.Record) (X : Occupation d L) :
    ((G.contour s).card:ℝ) ≤ 2 * G.pay U s X (G.centers 0) := by
  let Q := G.centers 0
  let m := fun x => if G.kind s x = .low then 1 + |G.u U X 0 x| else 0
  let p := fun x y => if G.kind s x = .full ∧ G.kind s y = .void ∧
    torusMaxDist x y ≤ G.q then (1:ℝ) else 0
  have hm (x) : 0 ≤ m x := by unfold m; split <;> positivity
  have hp (x y) : 0 ≤ p x y := by unfold p; split <;> positivity
  have hl (x) : 0 ≤ ∑ y ∈ Q, p x y := Finset.sum_nonneg fun y _ => hp x y
  have hr (x) : 0 ≤ ∑ y ∈ Q, p y x := Finset.sum_nonneg fun y _ => hp y x
  calc
    _ = ∑ _x ∈ G.contour s, (1:ℝ) := by simp

    _ ≤ ∑ x ∈ G.contour s, (m x + (∑ y ∈ Q, p x y) + ∑ y ∈ Q, p y x) := by
      refine Finset.sum_le_sum fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with h|⟨y,hy,hd,h|h⟩
      · have hh : 1 ≤ m x := by simp [m,h]
        exact hh.trans ((le_add_of_nonneg_right (hl x)).trans (le_add_of_nonneg_right (hr x)))
      · have hh : 1 ≤ ∑ z ∈ Q, p x z :=
          (show (1:ℝ) ≤ p x y by simp [p,h.1,h.2,hd]).trans
            (Finset.single_le_sum (f := p x) (fun z _ => hp x z) hy)
        linarith only [hh,hm x,hr x]
      · have hdy : torusMaxDist y x ≤ G.q := by rwa [torusMaxDist_comm]
        have hh : 1 ≤ ∑ z ∈ Q, p z x :=
          (show (1:ℝ) ≤ p y x by simp [p,h.1,h.2,hdy]).trans
            (Finset.single_le_sum (f := fun z => p z x) (fun z _ => hp z x) hy)
        linarith only [hh,hm x,hl x]
    _ ≤ ∑ x ∈ Q, (m x + (∑ y ∈ Q, p x y) + ∑ y ∈ Q, p y x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun x _ _ => add_nonneg (add_nonneg (hm x) (hl x)) (hr x)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_comm (f := fun x y => p y x)]
      change _ ≤ 2 * ((∑ x ∈ Q, m x) + ∑ x ∈ Q, ∑ y ∈ Q, p x y)
      linarith only [show 0 ≤ ∑ x ∈ Q, m x from Finset.sum_nonneg fun x _ => hm x]

theorem collar_bound (U : ℝ) (s : G.Record) (X : Occupation d L) {r : ℕ} (hr : 1 ≤ r) :
    ((G.collar s r).card:ℝ) ≤ 2 * 3^d.toNat * (r:ℝ)^d.toNat * G.pay U s X (G.centers 0) := by
  have hsub : G.collar s r ⊆ (G.contour s).biUnion (neighborhood d G.q r) := by
    intro x hx
    obtain ⟨hxc,y,hy,hd⟩ := Finset.mem_filter.mp hx
    have hyc := (Finset.mem_filter.mp hy).1
    rw [centers_zero] at hxc hyc
    obtain ⟨k,hk,he⟩ := near_offset (r := r) G.grid.positive G.grid.divides hxc hyc hd
    exact Finset.mem_biUnion.mpr ⟨y,hy,Finset.mem_image.mpr
      ⟨k,Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (hk i),he.symm⟩⟩
  have hc : (G.collar s r).card ≤ (G.contour s).card * (2*r+1)^d.toNat := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    simpa only [Finset.sum_const,smul_eq_mul] using
      (Finset.sum_le_sum (s := G.contour s) (fun z _ => neighborhood_card (q := G.q) (r := r) z))
  have h' : (G.collar s r).card ≤ (G.contour s).card * (3*r)^d.toNat :=
    hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have ht := mul_le_mul_of_nonneg_right (G.contour_size U s X)
    (show 0 ≤ ((3:ℝ)*r)^d.toNat by positivity)
  apply le_trans (by exact_mod_cast h') (ht.trans_eq ?_)
  rw [mul_pow]; ring

end ExactHubbard.Layout
