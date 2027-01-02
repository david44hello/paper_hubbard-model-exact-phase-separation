-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MixedBlock
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {i : ℕ} {a x y : V d L} {U b : ℝ}
  {X : Occupation d L} {A : SetOfSites d L}

lemma no_pair (h : G.pay U s X A < 1) (hx : x ∈ A) (hy : y ∈ A)
    (hf : G.kind s x = .full) (hl : G.kind s y = .void) (hd : torusMaxDist x y ≤ G.q) :
    False := by
  let p := fun u v => if G.kind s u = .full ∧ G.kind s v = .void ∧
    torusMaxDist u v ≤ G.q then (1:ℝ) else 0
  have hp (u v) : 0 ≤ p u v := by unfold p; split <;> positivity
  have hh : 1 ≤ ∑ v ∈ A, p x v := (show (1:ℝ) ≤ p x y by simp [p,hf,hl,hd]).trans
    (Finset.single_le_sum (f := p x) (fun v _ => hp x v) hy)
  have ht : 1 ≤ ∑ u ∈ A, ∑ v ∈ A, p u v := hh.trans
    (Finset.single_le_sum (f := fun u => ∑ v ∈ A, p u v)
      (fun u _ => Finset.sum_nonneg fun v _ => hp u v) hx)
  exact h.not_ge (ht.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun u _ => by
    split <;> positivity)))

lemma amount_zero (h : G.pay U s X A < 1) : G.pay U s X A = 0 := by
  rw [pay,Finset.sum_eq_zero,Finset.sum_eq_zero,add_zero]
  · intro x hx
    refine Finset.sum_eq_zero fun y hy => ite_eq_right ?_
    rintro ⟨hf,hl,hd⟩
    exact G.no_pair h hx hy hf hl hd
  · exact fun x hx => ite_eq_right fun hm => h.not_ge (G.mix_paid U X hx hm)

lemma counts_nonneg (s : G.Record) (A : SetOfSites d L) :
    0 ≤ G.fullCount s A ∧ 0 ≤ G.otherCount s A := by
  unfold fullCount otherCount; constructor <;> positivity

lemma solid_grid {m : ℕ} (hm : m * G.q ≤ L) (ha : a ∈ G.centers 0)
    (hz : G.pay U s X (gridBox d L G.q m a) = 0) :
    (∀ x ∈ gridBox d L G.q m a, G.kind s x = .full) ∨
    (∀ x ∈ gridBox d L G.q m a, G.kind s x = .void) := by
  let A := gridBox d L G.q m a
  have h := G.iso U s X hm ha
  dsimp only at h
  rw [hz,mul_zero] at h
  rcases mul_eq_zero.mp (le_antisymm h (mul_nonneg (G.counts_nonneg s A).1
    (G.counts_nonneg s A).2)) with h|h
  · right
    intro x hx
    rcases G.kind_mem s x with hf|hl|hm'
    · have hp : 0 < G.fullCount s A :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hf⟩⟩)
      exact (hp.ne' h).elim
    · exact hl
    · exact (zero_lt_one.not_ge ((G.mix_paid U X hx hm').trans hz.le)).elim
  · left
    intro x hx
    by_contra hf
    have hp : 0 < G.otherCount s A :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hf⟩⟩)
    exact hp.ne' h

lemma no_mixed (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (hz : G.pay U s X A = 0) (hsub : G.baseSet i a ⊆ A)
    (hp : G.tag s i a ≠ .none) : G.tag s i a = .full ∨ G.tag s i a = .low := by
  have hn : ¬mixedTag (G.tag s i a) := by
    intro hm
    have h := (G.mixed_pay hs hx hu hb hi ha hm).trans ((G.pay_mono U s X hsub).trans hz.le)
    have ht := rate_pos d
    have hg := (prior_gap hb.1 i).1
    have hq := G.positive i
    exact (show 0 < contourRate d * gap b i * (G.mult i:ℝ)^(d.toNat-1) by positivity).not_ge h
  cases h : G.tag s i a <;> simp_all [mixedTag]

end ExactHubbard.Layout
