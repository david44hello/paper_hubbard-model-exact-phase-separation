-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LevelBudget
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c D α : ℝ} {s : G.Record} {X : Occupation d L} {i : ℕ}

lemma top_noise (h : G.Ready U b c D) (s : G.Record) :
    D * G.unitRate U b c G.k * G.noise U b c G.k ^ 2 * G.seenVolume U s G.k ≤
    fixedLoss D (G.scale U G.k) * volume d U L := by
  have hd := h.hd
  have ht := G.unit_pos h.hu h.hb.1 h.hc.1 G.k
  have hn : G.unitRate U b c G.k ≤ 1 :=
    (G.unit_cap h le_rfl).trans ((mul_le_of_le_one_left (dyad_nn _) h.hc.2).trans
      (pow_le_one₀ (by norm_num) (by norm_num)))
  have h₁ := mul_le_of_le_one_right hd.le hn
  have hv : 0 ≤ volume d U L := div_nonneg (Nat.cast_nonneg _)
    (pow_pos (HubbardSurface.polaronR_pos d h.hu) _).le
  apply (mul_le_mul_of_nonneg_left (G.seen_total h.hu s G.k le_rfl) (by positivity)).trans
  apply mul_le_mul_of_nonneg_right _ hv
  apply (mul_le_mul h₁ (h.noise _ le_rfl) (sq_nonneg _) hd.le).trans_eq
  unfold fixedLoss
  ring

lemma level_budget (h : G.Ready U b c D) (hs : s ∈ G.leaves) (hx : G.Fits b U s X)
    (hi : i ≤ G.k) :
    G.levelCost U b c D s i ≤
      faceCost d D * c * (G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.centers 0)) * dyad i +
        if i = G.k then fixedLoss D (G.scale U G.k) * volume d U L else 0 := by
  rw [G.level_split,faceCost]
  have hh := G.mixed_cost h hs hx hi
  rcases hi.eq_or_lt with rfl|ht
  · rw [ite_eq_left rfl]
    have hp := G.pay_nonneg U s X (G.centers 0)
    have hd := h.hd
    have hc := h.hc.1
    have hl := G.positive_scale h.hu 0
    have ht := dyad_nn G.k
    have h₀ : 0 ≤ D*3^d.toNat*c*G.scale U 0^(d.toNat-1)*G.pay U s X (G.centers 0)*dyad G.k :=
      by positivity
    linarith only [h₀,G.top_noise h s,hh]
  · rw [ite_eq_right ht.ne]
    linarith only [G.small_noise h hs hx ht,hh]

theorem volume_budget_bound (h : G.Ready U b c D) (hs : s ∈ G.leaves)
    (hx : G.Fits b U s X) (hc : faceCost d D * c ≤ α) :
    G.volumeCost U b c D s ≤
      α * G.scale U 0 ^ (d.toNat-1) * G.pay U s X (G.centers 0) +
        fixedLoss D (G.scale U G.k) * volume d U L := by
  have hn := G.pay_nonneg U s X (G.centers 0)
  have hf := face_pos d h.hd
  have hb := G.positive_scale h.hu 0
  have hp := h.hc.1
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (G.k+1)) _ =>
    G.level_budget h hs hx (Nat.le_of_lt_succ i.isLt)
  rw [Finset.sum_add_distrib] at hsum
  apply hsum.trans
  apply add_le_add
  · apply (sum_dyad _ (by positivity)).trans
    rw [mul_assoc α]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  · rw [Finset.sum_eq_single (Fin.last G.k)]
    · simp
    · intro i _ hi
      exact ite_eq_right fun he => hi (Fin.ext he)
    · simp

end ExactHubbard.Layout
