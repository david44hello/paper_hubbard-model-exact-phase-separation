-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ChainProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c : ℝ} {s : G.Record} {a : V d L} {X : Occupation d L}

/-- The top reading must be refined for every intermediate charge. -/
lemma middle_top (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hk : 0 < G.k)
    (ha : a ∈ G.centers G.k) (hm : G.u U X G.k a ∈ Set.Icc (3*b) (1-3*b)) :
    G.expanded s G.k a := by
  by_contra he
  have ht := G.top_read (G.leaf_reached hs) ha
  have hd : G.deep s G.k a := by
    by_contra hn
    exact G.quiet hs G.k a ⟨⟨le_rfl,hk,ha,ht,he⟩,hn⟩
  have hf := hx _ le_rfl a ha
  have hw := (margin_range hb.1 G.k).2
  rcases hd.2.1 with h|h
  · simp only [h] at hf
    linarith only [hb.1,hf.1,hw,hm.2]
  · simp only [h] at hf
    linarith only [hb.1,(abs_le.mp hf).2,hw,hm.1]

def topCount (U b : ℝ) (X : Occupation d L) :=
  ∑ a ∈ G.centers G.k, if G.u U X G.k a ∈ Set.Icc (3*b) (1-3*b) then (1:ℝ) else 0

lemma top_bound (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hk : 0 < G.k)
    (hM : 20 ≤ G.M) (hm : G.M+2 ≤ G.mult 1) :
    G.topCount U b X ≤ 3^d.toNat * G.pay U s X (G.centers 0) := by
  apply le_trans _ (G.sum_pay_triple U s X le_rfl)
  refine Finset.sum_le_sum fun a ha => ?_
  split
  · rename_i h
    exact G.contour_b hs hx hu hb hM (fun _ => hm) le_rfl ha (G.middle_top hs hx hb hk ha h)
  · exact G.pay_nonneg _ _ _ _

lemma top_mean (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hk : 0 < G.k)
    (hM : 20 ≤ G.M) (hm : G.M+2 ≤ G.mult 1) (c : ℝ) (ψ : Vec d L) :
    ∑ X, ‖ψ X‖^2 * G.topCount U b X ≤ 3^d.toNat * G.expectedPay U b c ψ := by
  rw [expectedPay]
  simp only [payment]
  rw [Finset.sum_comm (s := G.leaves),Finset.mul_sum]
  refine Finset.sum_le_sum fun X _ => ?_
  calc
    _ = ∑ s ∈ G.leaves, ‖G.localized U b c s ψ X‖^2 * G.topCount U b X := by
      simp_rw [G.norm_localized,← Finset.sum_mul,G.amplitude_total,one_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun s hs => ?_
      by_cases hn : G.amplitude U b c s X = 0
      · simp [G.norm_localized,hn]
      rw [mul_left_comm (3^d.toNat:ℝ)]
      exact mul_le_mul_of_nonneg_left
        (G.top_bound hs (G.leaf_fits hb.1 hs hn) hu hb hk hM hm) (sq_nonneg _)

def topMass (U : ℝ) := rhoStarConst d * G.scale U G.k ^ d.toNat

lemma top_mass_pos (hu : 0 < U) : 0 < G.topMass U :=
  mul_pos (Sec1.rhoStarConst_pos d) (pow_pos (G.positive_scale hu _) _)

theorem count_events (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hk : 0 < G.k)
    (hM : 20 ≤ G.M) (hm : G.M+2 ≤ G.mult 1) (c : ℝ) (ψ : Vec d L)
    {r : ℝ} (hr : r ≤ (1/2-3*b)*G.topMass U) :
    ∑ a ∈ G.centers G.k, eventMass ψ (smooth (d := d) (G.χsq G.k a) (G.topMass U / 2)) r
      ≤ 3^d.toNat * G.expectedPay U b c ψ := by
  apply le_trans _ (G.top_mean hu hb hk hM hm c ψ)
  unfold eventMass
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun X _ => ?_
  rw [topCount,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h
    rw [smooth,abs_le] at h
    have hp := G.top_mass_pos hu
    have hv : G.u U X G.k a ∈ Set.Icc (3*b) (1-3*b) := by
      rw [u]
      exact ⟨(le_div_iff₀ hp).mpr (by linarith only [h.1,hr]),
        (div_le_iff₀ hp).mpr (by linarith only [h.2,hr])⟩
    rw [ite_eq_left hv,mul_one]
  · split <;> positivity

end ExactHubbard.Layout
