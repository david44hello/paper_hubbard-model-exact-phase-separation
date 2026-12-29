-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowProof
public import ExactHubbard.SpatialProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {U b c₅ : ℝ} (G : Layout d L)
    {s : G.Record} {X : Occupation d L}

lemma pure_of_zero (h : G.pay U s X (G.centers 0) = 0) :
    (∀ x ∈ G.centers 0, G.kind s x = .full) ∨
    (∀ x ∈ G.centers 0, G.kind s x = .void) := by
  let a := cornerOf d L G.q (0 : V d L)
  have ha : a ∈ corners d L G.q := cornerOf_mem_corners _ _
  have hz : a ∈ G.centers 0 := by rwa [G.centers_zero]
  have hm : L / G.q * G.q ≤ L := Nat.div_mul_le_self _ _
  have he : gridBox d L G.q (L / G.q) a = G.centers 0 := by
    rw [G.centers_zero]
    refine Finset.eq_of_subset_of_card_le (gridBox_subset_corners G.grid.divides ha) ?_
    rw [card_gridBox G.grid.positive hm,card_block_corners G.grid.divides]
  have hb := G.solid_grid (s := s) (U := U) (X := X) hm hz (by rwa [he])
  rwa [he] at hb

lemma zero_of_pure (U : ℝ) (X : Occupation d L)
    (h : (∀ x ∈ G.centers 0, G.kind s x = .full) ∨
      (∀ x ∈ G.centers 0, G.kind s x = .void)) : G.pay U s X (G.centers 0) = 0 := by
  rw [pay,Finset.sum_eq_zero,Finset.sum_eq_zero,add_zero]
  · intro x hx
    refine Finset.sum_eq_zero fun y hy => ?_
    rcases h with h|h <;> simp [h x hx,h y hy]
  · intro x hx
    rcases h with h|h <;> simp [h x hx]

lemma low_solid_total (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hl : ∀ x ∈ G.centers 0, G.kind s x = .void) :
    (torusSites d L:ℝ) - X.card ≤ lower d b / 3 * volume d U L := by
  have hs' := G.leaf_reached hs
  have hsol : G.solid s (G.centers 0) .low := ⟨Or.inr rfl,hl⟩
  have hcharge (a) (ha : a ∈ G.centers G.k) :
      ∑ x ∈ G.baseSet G.k a, G.cubeCharge X x ≤
        ∑ _x ∈ G.baseSet G.k a, lower d b / 3 * G.scale U 0 ^ d.toNat := by
    have hm := (G.solid_mean hs' hx hu hb le_rfl ha hsol (G.included le_rfl ha)
      (G.top_read hs' ha)).2 rfl
    have hz := G.positive_scale hu G.k
    have hr := Sec1.rhoStarConst_pos d
    rw [u,div_le_iff₀ (by positivity)] at hm
    simp only [χsq,Finset.sum_mul] at hm
    rw [Finset.sum_comm] at hm
    refine hm.trans_eq ?_
    rw [Finset.sum_const,nsmul_eq_mul,G.base_card le_rfl ha]
    simp only [scale,sideAt,G.base,one_mul,Nat.cast_mul,Nat.cast_pow,lower]
    rw [mul_div_assoc (G.mult G.k:ℝ),mul_pow]
    ring
  have h := Finset.sum_le_sum hcharge
  rw [G.sum_baseSet_eq le_rfl,G.sum_baseSet_eq le_rfl,G.total_charge,Finset.sum_const,nsmul_eq_mul] at h
  rw [← G.base_volume]
  linarith only [h]

lemma low_solid_charge (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hs : s ∈ G.leaves) (hl : ∀ x ∈ G.centers 0, G.kind s x = .void)
    {ψ : Vec d L} (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) :
    expect (chargeOp (d := d) Finset.univ) ψ ≤ lower d b / 3 * volume d U L := by
  have h (X : Occupation d L) : (⟪ψ X,chargeOp (d := d) Finset.univ ψ X⟫_ℂ).re ≤
      ‖ψ X‖^2 * (lower d b/3 * volume d U L) := by
    by_cases hz : ψ X = 0
    · simp [hz]
    have hx := G.leaf_fits hb.1 hs (show G.amplitude U b c₅ s X ≠ 0 from fun he => hz (ho X he))
    have hh := mul_le_mul_of_nonneg_left (G.low_solid_total hu hb hs hx hl) (sq_nonneg ‖ψ X‖)
    rw [chargeOp,localVacancies_eq,add_sub_cancel_right,sites_card,LinearMap.sub_apply,
      LinearMap.smul_apply,Module.End.one_apply,PiLp.sub_apply,PiLp.smul_apply,localElectrons_apply]
    simp only [Finset.mem_univ,Finset.filter_true,inner_sub_right,inner_smul_right,
      ← smul_eq_mul,inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
    linarith only [hh]
  rw [expect,PiLp.inner_apply,Complex.re_sum]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun X _ => h X
  rwa [← Finset.sum_mul,← EuclideanSpace.norm_sq_eq,hn,one_pow,one_mul] at hh

end ExactHubbard.Layout
