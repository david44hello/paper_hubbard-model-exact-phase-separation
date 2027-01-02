-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Windows
public import ExactHubbard.ChargeGrid
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {i : ℕ} {a : V d L} {U b w : ℝ} {X : Occupation d L}

lemma block_bound (hs : G.reached s) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : 0 < b) (hw : 0 ≤ w) (h : margin b i ≤ w) (hi : i ≤ G.k)
    (ha : a ∈ G.centers i) (hp : G.tag s i a ≠ .none) :
    G.sandwich U w s X i a := by
  have ht := fun j (hj : j ≤ i) y (hy : y ∈ G.centers j) (hp : G.tag s j y ≠ .none)
      (hn : ¬G.expanded s j y) => G.tip_bound hs hx hu hw
        ((margin_mono hb hj).trans h) (hj.trans hi) hy hp hn
  constructor
  · exact G.on_tips hs hi ha hp _ _ fun j hj y hy h₁ h₂ => (ht j hj y hy h₁ h₂).1
  · exact G.on_tips hs hi ha hp _ _ fun j hj y hy h₁ h₂ => (ht j hj y hy h₁ h₂).2

lemma open_bound (hs : G.reached s) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : 0 < b) (hi : i ≤ G.k) (ha : a ∈ G.centers i) (he : G.expanded s i a) :
    G.sandwich U (prior b i) s X i a := by
  have h : margin b (i-1) ≤ prior b i := by rw [prior,ite_eq_right he.1.ne']
  have ht := fun y (hy : y ∈ G.centers (i-1)) (hp : G.tag s (i-1) y ≠ .none) =>
    G.block_bound hs hx hu hb (prior_gap hb i).2.1 h (by omega) hy hp
  constructor
  · exact G.on_open hs hi ha he _ _ fun y hy hp => (ht y hy hp).1
  · exact G.on_open hs hi ha he _ _ fun y hy hp => (ht y hy hp).2

def fullCount (s : G.Record) (A : SetOfSites d L) : ℝ :=
  (A.filter fun x => G.kind s x = .full).card

def otherCount (s : G.Record) (A : SetOfSites d L) : ℝ :=
  (A.filter fun x => G.kind s x ≠ .full).card

lemma count_eq (s : G.Record) (A : SetOfSites d L) :
    G.fullCount s A + G.otherCount s A = A.card := by
  unfold fullCount otherCount
  exact_mod_cast Finset.card_filter_add_card_filter_not (s := A) (fun x => G.kind s x = .full)

lemma count_sum (s : G.Record) (A : SetOfSites d L) (lo hi : ℝ) :
    (∑ x ∈ A, if G.kind s x = .full then lo else hi) =
      G.fullCount s A * lo + G.otherCount s A * hi := by
  simp only [fullCount,otherCount,← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp_all

lemma bounds_of_sandwich (hu : 0 < U) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (h : G.sandwich U w s X i a) :
    let A := G.baseSet i a
    let m := G.fullCount s A
    let n := G.otherCount s A
    let p := G.pay U s X A
    m*(1-w)-n*(w/6)-p ≤ A.card * G.u U X i a ∧
    A.card * G.u U X i a ≤ m*(2+w)+n*(w/6)+p := by
  have hc : (∑ x ∈ G.baseSet i a, G.mixCost U s X x) ≤
      G.pay U s X (G.baseSet i a) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split <;> positivity)
  rw [sandwich,Finset.sum_add_distrib,Finset.sum_sub_distrib,G.block_sum hu X hi ha] at h
  unfold lo hiField at h
  rw [G.count_sum,G.count_sum] at h
  dsimp only
  constructor <;> linarith only [h.1,h.2,hc]

lemma iso (U : ℝ) (s : G.Record) (X : Occupation d L)
    {m : ℕ} (hm : m * G.q ≤ L) (ha : a ∈ G.centers 0) :
    let A := gridBox d L G.q m a
    G.fullCount s A * G.otherCount s A ≤
      3 ^ d.toNat * (m:ℝ) ^ (d.toNat+1) * G.pay U s X A := by
  rw [G.centers_zero] at ha
  exact signed_grid_bound G.grid hm ha (G.kind s) (G.kind_mem s) (G.u U X 0)

end ExactHubbard.Layout
