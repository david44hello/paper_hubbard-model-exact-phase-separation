-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CollarDefects
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] (G : Layout d L) {s : G.Record}
    {X : Occupation d L} {b U : ℝ} {T : SetOfSites d L}

def lowFamily (s : G.Record) (T : SetOfSites d L) : Finset (SetOfSites d L) :=
  (Finset.range (G.k+1)).biUnion fun i =>
    ((G.centers i).filter fun a => ¬G.expanded s i a ∧ G.tag s i a = .low ∧
      G.baseSet i a ⊆ T).image (G.baseSet i)

lemma member_low (s : G.Record) (T A : SetOfSites d L) :
    A ∈ G.lowFamily s T ↔ ∃ i ≤ G.k, ∃ a ∈ G.centers i,
      ¬ G.expanded s i a ∧ G.tag s i a = .low ∧ G.baseSet i a ⊆ T ∧ G.baseSet i a = A := by
  simp [lowFamily,Finset.mem_biUnion,Finset.mem_image,and_assoc]

lemma low_cover (hs : s ∈ G.leaves)
    (hl : ∀ x ∈ T, G.kind s x = .void)
    (hd : ∀ x ∈ G.centers 0, G.kind s x = .void → x ∉ G.collar s G.M → x ∈ T) :
    ∃ H ⊆ G.lowFamily s T, (H : Set (SetOfSites d L)).PairwiseDisjoint id ∧
      H.biUnion id = T := by
  have he : (G.lowFamily s T).biUnion id = T := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨A,hA,hx⟩
      obtain ⟨i,hi,a,ha,_,_,ht,rfl⟩ := (G.member_low s T A).mp hA
      exact ht hx
    intro hx
    have h := hl x hx
    have hh : G.inherits s x .low := by
      unfold kind at h
      split_ifs at h; simp_all
    obtain ⟨i,hi,a,ha,hx',hn,ht⟩ := hh
    have hp : G.tag s i a ≠ .none := by simp [ht]
    refine ⟨_,(G.member_low s T _).mpr ⟨i,hi,a,ha,hn,ht,?_,rfl⟩,hx'⟩
    intro y hy
    by_cases hz : i = 0
    · subst i
      rw [G.base_eq ha,Finset.mem_singleton] at hx' hy
      rwa [hy,← hx']
    apply hd y (G.included hi ha hy)
    · rw [G.inherited_kind (G.leaf_reached hs) hi ha hy hp hn,ht]; rfl
    exact Finset.disjoint_left.mp (G.tip_away hs ⟨hi,Nat.pos_of_ne_zero hz,ha,hp,hn⟩) hy
  obtain ⟨H,hH,hD,hU⟩ := maximal_cover (G.lowFamily s T) (by
    intro A hA B hB x hx hy
    obtain ⟨i,hi,a,ha,_,_,_,rfl⟩ := (G.member_low s T A).mp hA
    obtain ⟨j,hj,b,hb,_,_,_,rfl⟩ := (G.member_low s T B).mp hB
    rcases le_total i j with h|h
    · exact Or.inl (G.nested_of_meet h hj ha hb hx hy)
    · exact Or.inr (G.nested_of_meet h hi hb ha hy hx))
  exact ⟨H,hH,hD,hU.trans he⟩

lemma low_block_charge (hu : 0 < U) (hb : 0 < b) (hx : G.Fits b U s X)
    {A : SetOfSites d L} (hA : A ∈ G.lowFamily s T) :
    ∑ x ∈ A, G.cubeCharge X x ≤ ∑ _x ∈ A, lower d b/3 * G.scale U 0 ^ d.toNat := by
  obtain ⟨i,hi,a,ha,_,ht,_,rfl⟩ := (G.member_low s T A).mp hA
  have h := hx i hi a ha
  simp only [ht] at h
  have hh : G.u U X i a ≤ b/3 := by
    unfold margin at h
    linarith only [(abs_le.mp h).2,show 0 ≤ (1/2:ℝ)^i*b by positivity]
  have hr := Sec1.rhoStarConst_pos d
  have hz := G.positive_scale hu 0
  rw [Finset.sum_congr rfl (fun x hx => G.charge_eq hu X (G.included hi ha hx)),
    ← Finset.mul_sum,G.block_sum hu X hi ha,Finset.sum_const,nsmul_eq_mul,lower]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity :
    0 ≤ rhoStarConst d * G.scale U 0 ^ d.toNat * ((G.baseSet i a).card:ℝ))]

theorem low_blocks (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (ht : T ⊆ G.centers 0) (hl : ∀ x ∈ T, G.kind s x = .void)
    (hd : ∀ x ∈ G.centers 0, G.kind s x = .void → x ∉ G.collar s G.M → x ∈ T) :
    ∑ a ∈ T, G.cubeCharge X a ≤ lower d b / 3 * G.lowVolume U s := by
  have hh : ∑ x ∈ T, G.cubeCharge X x ≤ ∑ _x ∈ T, lower d b/3 * G.scale U 0 ^ d.toNat := by
    obtain ⟨H,hH,hD,he⟩ := G.low_cover hs hl hd
    rw [← he,Finset.sum_biUnion hD,Finset.sum_biUnion hD]
    exact Finset.sum_le_sum fun _ ha => G.low_block_charge hu hb.1 hx (hH ha)
  have hsub : T ⊆ (G.centers 0).filter fun x => G.kind s x = .void :=
    fun x h => Finset.mem_filter.mpr ⟨ht h,hl x h⟩
  have hr := Sec1.rhoStarConst_pos d
  have hz := G.positive_scale hu 0
  have hp := hb.1
  apply hh.trans
  rw [Finset.sum_const,nsmul_eq_mul,lowVolume,lower]
  have hle : (T.card:ℝ) ≤ ((G.centers 0).filter fun x => G.kind s x = .void).card :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  linarith only [mul_le_mul_of_nonneg_left hle (by positivity :
    0 ≤ b * rhoStarConst d * G.scale U 0 ^ d.toNat)]

end ExactHubbard.Layout
