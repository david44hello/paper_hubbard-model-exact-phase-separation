-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LocalAverage
public import ExactHubbard.ContourAlgebra
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {s : G.Record} {i : ℕ} {a : V d L} {U b : ℝ} {X : Occupation d L}

lemma mix_paid (U : ℝ) (X : Occupation d L) {A : SetOfSites d L}
    (ha : a ∈ A) (hk : G.kind s a = .low) : 1 ≤ G.pay U s X A := by
  have hm : 1 ≤ G.mixCost U s X a := by simp [mixCost,hk]
  have hn (x : V d L) (_ : x ∈ A) : 0 ≤ G.mixCost U s X x := by
    unfold mixCost; split <;> positivity
  refine (hm.trans (Finset.single_le_sum hn ha)).trans (le_add_of_nonneg_right ?_)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split <;> positivity

lemma rate_area (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (ht : G.tag s i a = .neither) :
    contourRate d * gap b i * (G.mult i:ℝ)^(d.toNat-1) ≤ G.pay U s X (G.baseSet i a) := by
  have hr := G.leaf_reached hs
  have htag : G.tag s i a ≠ .none := by simp [ht]
  have had := (G.tag_origin hr hi htag).1
  have hp : 0 < i := by
    by_contra! h
    rw [ht] at had
    simp [admissibleMark,Nat.eq_zero_of_le_zero h] at had
  have he : G.expanded s i a := by
    by_contra hn
    apply G.quiet hs i a
    exact ⟨⟨hi,hp,ha,htag,hn⟩,fun hd => by have := hd.2.1; simp [ht] at this⟩
  have hw := G.open_bound hr hx hu hb.1 hi ha he
  obtain ⟨hl,hu'⟩ := G.bounds_of_sandwich hu hi ha hw
  have hfit := hx i hi a ha
  simp only [ht] at hfit
  have hg := prior_gap hb.1 i
  have hm : prior b i ≤ 1/4 := by
    linarith only [hg.1,hg.2.2.1,hg.2.2.2,(margin_range hb.1 i).2,hb.2]
  have hA := G.pay_nonneg U s X (G.baseSet i a)
  have hB := mismatch (show 0 ≤ G.fullCount s (G.baseSet i a) by unfold fullCount; positivity)
    (show 0 ≤ G.otherCount s (G.baseSet i a) by unfold otherCount; positivity) hA
    (G.count_eq s (G.baseSet i a)) hg.2.1 hm hg.2.2.1 hl hu' hfit
  rw [G.base_card hi ha,Nat.cast_pow] at hB
  have hsize : G.mult i * G.q ≤ L := Nat.le_of_dvd (NeZero.pos L) (G.level_fits hi)
  have hc := G.included hi ha (G.center_base hi ha)
  exact area_estimate d (by exact_mod_cast G.positive i) hA hB (G.iso U s X hsize hc)

def mixedTag (m : Mark) := m = .neither ∨ m = .thin ∨ m = .high ∨ m = .negative

lemma mixed_pay (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (ht : mixedTag (G.tag s i a)) :
    contourRate d * gap b i * (G.mult i:ℝ)^(d.toNat-1) ≤ G.pay U s X (G.baseSet i a) := by
  rcases ht with h|h
  · exact G.rate_area hs hx hu hb hi ha h
  have hr := G.leaf_reached hs
  have hp : G.tag s i a ≠ .none := by rcases h with h|h|h <;> simp [h]
  have had := (G.tag_origin hr hi hp).1
  have hz : i = 0 := by
    by_contra hn
    rcases h with h|h|h <;> simp [admissibleMark,h,hn] at had
  subst i
  have ha' := G.center_base hi ha
  have hk : G.kind s a = .low := by
    rw [G.inherited_kind hr hi ha ha' hp (by simp [expanded])]
    rcases h with h|h|h <;> simp [markKind,h]
  rw [G.base,Nat.cast_one,one_pow,mul_one]
  have hgap : gap b 0 ≤ 1 := by norm_num [gap]; linarith only [hb.2]
  exact ((mul_le_of_le_one_left (prior_gap hb.1 _).1.le (rate_le d)).trans hgap).trans
    (G.mix_paid U X ha' hk)

theorem contour_a (hs : s ∈ G.leaves) (hx : G.Fits b U s X) (hu : 0 < U)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hi : i ≤ G.k) (ha : a ∈ G.centers i)
    (ht : mixedTag (G.tag s i a)) :
    contourRate d * gap b i * G.scale U i ^ (d.toNat-1) ≤
      G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.baseSet i a) := by
  have h : G.scale U i = G.mult i * G.scale U 0 := by
    rw [scale,scale,sideAt,sideAt,G.base,one_mul,Nat.cast_mul,mul_div_assoc]
  rw [h,mul_pow,← mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_left (G.mixed_pay hs hx hu hb hi ha ht)
    (pow_pos (G.positive_scale hu _) _).le

end ExactHubbard.Layout
