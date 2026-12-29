-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CubeErrors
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

def signedSize (U : ℝ) (a : V d L) (ψ : Vec d L) :=
  1 + ∑ X, ‖ψ X‖^2 * |G.u U X 0 a|

lemma label_penalty_pos (hb : 0 < b) : 0 < labelPenalty b := by
  unfold labelPenalty
  positivity

lemma negative_price (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (ha : a ∈ G.centers 0) (hn : ‖ψ‖ = 1)
    (hneg : ∀ X, ψ X ≠ 0 → G.u U X 0 a ≤ -(b/8)) :
    G.signedSize U a ψ ≤ labelPenalty b * G.doubleFraction U a ψ := by
  have he : (1:ℝ) = ∑ X, ‖ψ X‖^2 := by rw [← EuclideanSpace.norm_sq_eq,hn,one_pow]
  unfold signedSize doubleFraction
  rw [he,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  by_cases h : ψ X = 0
  · simp [h]
  have ha' := hneg X h
  have hh := G.relative_nn hu a (vacant (d := d) X)
  rw [G.occupancy_split hu ha X] at hh
  have hD : 1 ≤ 432/b * G.relativeCount U a (FixedU.doublons (d := d) X) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hb.1]
    linarith only [hh,ha',hb.1]
  rw [abs_of_nonpos (by linarith only [ha',hb.1] : G.u U X 0 a ≤ 0),labelPenalty]
  linarith only [mul_le_mul_of_nonneg_left hD (sq_nonneg ‖ψ X‖),
    mul_nonneg (sq_nonneg ‖ψ X‖) hh]

lemma size_of_bounds (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (ha : a ∈ G.centers 0) (hraw : G.ConditionedCount U a ψ ν raw)
    (ht : ∀ i, 0 < ν.weight i → 0 ≤ T i)
    (hcut : ∀ i, 0 < ν.weight i → cut i ≤ raw i)
    (hloss : ν.mean (fun i => raw i - cut i) ≤ δ)
    (hprice : ∀ i, 0 < ν.weight i →
      ((b/9 ≤ cut i ∧ cut i ≤ 1-b/2) ∨ 2 ≤ cut i) → 1+cut i ≤ T i)
    (he : ι → ℝ) (he₀ : ∀ i, 0 ≤ he i) (he₁ : ν.mean he ≤ G.doubleFraction U a ψ)
    (hr : ∀ i, 0 < ν.weight i →
      (b/8 ≤ raw i ∧ raw i ≤ 1-3*b/4+he i) ∨ 2+3*b/4 ≤ raw i) :
    G.signedSize U a ψ ≤ ν.mean T + labelPenalty b * (δ + G.doubleFraction U a ψ) := by
  have h := ν.mean_le fun i hi => mixed_point hb (he₀ i) (hcut i hi) (ht i hi) (hr i hi) (hprice i hi)
  simp only [Law.mean_add,Law.mean_const,Law.mean_scale] at h
  have hd : 0 ≤ δ := (ν.mean_const 0).symm.le.trans
    ((ν.mean_le fun i hi => sub_nonneg.mpr (hcut i hi)).trans hloss)
  have hp : 0 ≤ 432/b := div_nonneg (by norm_num) hb.1.le
  unfold signedSize labelPenalty
  linarith only [hd,h,hraw.absolute hu ha,
    mul_le_mul_of_nonneg_left (add_le_add hloss he₁) hp]

lemma label_value (hb : 0 < b) (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ)
    (ha : a ∈ G.centers 0) {X : Occupation d L} (hx : ψ X ≠ 0) :
    let v := G.u U X 0 a
    match G.tag s 0 a with
    | .full => 1-b ≤ v ∧ v ≤ 2+b
    | .low => |v| ≤ b/6
    | .thin => b/8 ≤ v ∧ v ≤ 1-3*b/4
    | .high => 2+3*b/4 ≤ v
    | .negative => v ≤ -(b/8)
    | _ => True := by
  have hh := G.leaf_fits hb hs (fun he => hx (ho X he)) 0 (Nat.zero_le _) a ha
  have he : margin b 0 = b := by norm_num [margin]
  cases ht : G.tag s 0 a <;> simp only [ht,he] at hh ⊢ <;> exact hh

theorem mixed_price (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1)
    (ha : a ∈ G.collar s G.M) (hk : G.kind s a = .low)
    (hraw : G.ConditionedCount U a ψ ν raw)
    (ht : ∀ i, 0 < ν.weight i → 0 ≤ T i)
    (hcut : ∀ i, 0 < ν.weight i → cut i ≤ raw i)
    (hloss : ν.mean (fun i => raw i - cut i) ≤ δ)
    (hprice : ∀ i, 0 < ν.weight i →
      ((b/9 ≤ cut i ∧ cut i ≤ 1-b/2) ∨ 2 ≤ cut i) → 1+cut i ≤ T i) :
    G.signedSize U a ψ ≤ ν.mean T + labelPenalty b * (δ + G.doubleFraction U a ψ) := by
  have hc := (Finset.mem_filter.mp ha).1
  have hv := fun X hx => G.label_value hb.1 hs ho hc (X := X) hx
  obtain ⟨hr,he⟩ := G.read_collar hs ha
  have hm := (G.tag_origin (G.leaf_reached hs) (Nat.zero_le _) hr).1
  rw [he] at hk
  have hkind : G.tag s 0 a = .thin ∨ G.tag s 0 a = .high ∨ G.tag s 0 a = .negative := by
    simpa [admissibleMark,show G.tag s 0 a ≠ .full from fun h => by simp [h,markKind] at hk,
      show G.tag s 0 a ≠ .low from fun h => by simp [h,markKind] at hk] using hm
  rcases hkind with h|h|h <;> simp only [h] at hv
  · refine G.size_of_bounds hu hb hc hraw ht hcut hloss hprice
      (fun i => max 0 (raw i - (1-3*b/4))) (fun _ => le_max_left _ _)
      (hraw.upper hu hc fun X hx => (hv X hx).2) ?_
    exact fun i hi => Or.inl ⟨hraw.lower hu hc (fun X hx => (hv X hx).1) hi,
      by linarith only [le_max_right (0:ℝ) (raw i - (1-3*b/4))]⟩
  · refine G.size_of_bounds hu hb hc hraw ht hcut hloss hprice
      (fun _ => 0) (fun _ => le_rfl) (by rw [Law.mean_const]; exact G.double_nn hu _ _) ?_
    exact fun i hi => Or.inr (hraw.lower hu hc hv hi)
  have hd : 0 ≤ δ := (ν.mean_const 0).symm.le.trans
    ((ν.mean_le fun i hi => sub_nonneg.mpr (hcut i hi)).trans hloss)
  have ht' : 0 ≤ ν.mean T := (ν.mean_const 0).symm.le.trans (ν.mean_le ht)
  refine (G.negative_price hu hb hc hn hv).trans ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd)
    (label_penalty_pos hb.1).le).trans (le_add_of_nonneg_left ht')

end ExactHubbard.Layout
