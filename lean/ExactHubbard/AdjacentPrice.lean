-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.SignedPrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb
variable {L n r : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {U b c₅ : ℝ} {a x : V d L} {ψ : Vec d L} {P : Recorded d L n}
    {g : TJConf (V d L) → ℝ}
variable {ι : Type} [Fintype ι] {ν : Law ι} {raw : ι → ℝ}
variable {cut T : ι → ℝ} {δ : ℝ}

lemma raw_full (hu : 0 < U) (hb : 0 < b)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ)
    (ha : a ∈ G.collar s G.M) (hk : G.kind s a = .full)
    (hraw : G.ConditionedCount U a ψ ν raw) {i : ι} (hi : 0 < ν.weight i) :
    1-b ≤ raw i := by
  have hc := (Finset.mem_filter.mp ha).1
  have hm : G.tag s 0 a = .full := by
    have he := (G.read_collar hs ha).2.symm.trans hk
    cases hh : G.tag s 0 a <;> simp [hh,markKind] at he ⊢
  refine hraw.lower hu hc (fun X hx => ?_) hi
  have hv := G.label_value hb hs ho hc hx
  simp only [hm] at hv
  exact hv.1

lemma raw_void (hu : 0 < U) (hb : 0 < b)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ)
    (ha : a ∈ G.collar s G.M) (hk : G.kind s a = .void)
    (hraw : G.ConditionedCount U a ψ ν raw) :
    ν.mean (fun i => max 0 (raw i-b/6)) ≤ G.doubleFraction U a ψ := by
  have hc := (Finset.mem_filter.mp ha).1
  have hm : G.tag s 0 a = .low := by
    have he := (G.read_collar hs ha).2.symm.trans hk
    cases hh : G.tag s 0 a <;> simp [hh,markKind] at he ⊢
  refine hraw.upper hu hc fun X hx => ?_
  have hv := G.label_value hb hs ho hc hx
  simp only [hm] at hv
  exact (le_abs_self _).trans hv

lemma neighbor_price (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ)
    (ha : a ∈ G.collar s G.M) (hk : G.kind s a = .full)
    (hx : x ∈ G.collar s G.M) (hx' : G.kind s x = .void)
    {raw' cut' : ι → ℝ}
    (hraw : G.ConditionedCount U a ψ ν raw)
    (hraw' : G.ConditionedCount U x ψ ν raw')
    (ht : ∀ i, 0 < ν.weight i → 0 ≤ T i)
    (hcut : ∀ i, 0 < ν.weight i → cut i ≤ raw i)
    (hcut' : ∀ i, 0 < ν.weight i → cut' i ≤ raw' i)
    (hloss : ν.mean (fun i => raw i - cut i) ≤ δ)
    (hprice : ∀ i, 0 < ν.weight i → 1-2*b ≤ cut i → cut' i ≤ b/3 → 1 ≤ T i) :
    1 ≤ ν.mean T + labelPenalty b * (δ + G.doubleFraction U x ψ) := by
  let e := fun i => max 0 (raw' i-b/6)
  have he := G.raw_void hu hb.1 hs ho hx hx' hraw'
  have hv (i : ι) (hi : 0 < ν.weight i) : cut' i ≤ b/6 + e i := by
    unfold e
    linarith only [hcut' i hi,le_max_right (0:ℝ) (raw' i-b/6)]
  have h := ν.mean_le fun i hi => neighbor_point hb (show 0 ≤ e i from le_max_left _ _)
    (G.raw_full hu hb.1 hs ho ha hk hraw hi) (hcut i hi) (ht i hi) (hv i hi) (hprice i hi)
  simp only [Law.mean_add,Law.mean_const,Law.mean_scale] at h
  have hle : 216/b ≤ labelPenalty b := by
    unfold labelPenalty
    linarith only [penalty_large hb,show (432:ℝ)/b = 2*(216/b) by ring]
  have h₁ : 0 ≤ ν.mean (fun i => raw i - cut i) :=
    (ν.mean_const 0).symm.le.trans (ν.mean_le fun i hi => sub_nonneg.mpr (hcut i hi))
  have h₂ : 0 ≤ ν.mean e :=
    (ν.mean_const 0).symm.le.trans (ν.mean_le fun _ _ => le_max_left _ _)
  exact h.trans (add_le_add le_rfl (mul_le_mul hle (add_le_add hloss he)
    (add_nonneg h₁ h₂) (label_penalty_pos hb.1).le))

end ExactHubbard.Layout
