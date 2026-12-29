-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Charges
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim} {L : ℕ} [NeZero L] (G : Layout d L)

variable {U b c D ε : ℝ} {i : ℕ}

lemma site_nn (h : G.Ready U b c D) (s : G.Record) (x : V d L) :
    0 ≤ G.siteCost U b c D s x := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
  split <;> [exact G.density_nn h s i a; exact le_rfl]

lemma site_max (h : G.Ready U b c D) (s : G.Record) (x : V d L) :
    G.siteCost U b c D s x ≤ 4*D*(2:ℝ)^d.toNat := by
  have hd := h.hd
  refine le_trans ?_ (sum_dyad G.k (by positivity : 0 ≤ 4*D*(2:ℝ)^d.toNat))
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : i.val ≤ G.k := Nat.le_of_lt_succ i.isLt
  have h₁ := G.support_overlap hi x
  have hp := mul_le_mul_of_nonneg_right h₁
    (show 0 ≤ 4*D*dyad i from mul_nonneg (by positivity) (dyad_nn _))
  rw [Finset.sum_mul] at hp
  apply le_trans _ (hp.trans_eq (by ring))
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rw [one_mul]; exact G.density_max h s hi a
  · simp

theorem tilt_range (h : G.Ready U b c D)
    (hR : 4*D*(2:ℝ)^d.toNat ≤ polaronR d U ^ 2) (s : G.Record) (x : V d L) :
    G.tilt U b c D s x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (G.site_nn h s x) (sq_nonneg _),
    div_le_one_of_le₀ ((G.site_max h s x).trans hR) (sq_nonneg _)⟩

lemma total_site (h : G.Ready U b c D) (s : G.Record) :
    ∑ x, G.siteCost U b c D s x ≤
      4^d.toNat * polaronR d U ^ d.toNat * G.volumeCost U b c D s := by
  unfold siteCost volumeCost
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have hi := Nat.le_of_lt_succ i.isLt
  have hv := G.support_volume hi ha
  rw [← G.scale_identity h.hu,mul_pow] at hv
  rw [← Finset.sum_filter,show (Finset.univ.filter fun x => x ∈ G.support i a) =
    G.support i a by ext; simp,Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hv (G.density_nn h s i a)).trans_eq (by ring)

lemma exchange_budget (d : Dim) (hu : 16 ≤ U) (hR : 1 ≤ polaronR d U)
    (he : ε ∈ Set.Icc (0:ℝ) 1) :
    ε^2 * exchangeJ U ^ 4 * (4^d.toNat * polaronR d U ^ d.toNat) ≤ 1 := by
  have hp : 0 < U := by linarith
  have hJ : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have h₁ : exchangeJ U ≤ 1/4 := (div_le_iff₀ hp).mpr (by linarith)
  have h₂ : (4:ℝ)^d.toNat ≤ 4^3 :=
    pow_le_pow_right₀ (by norm_num) (by cases d <;> decide)
  have h₃ : exchangeJ U^3 * (4:ℝ)^d.toNat ≤ 1 := by
    apply (mul_le_mul (pow_le_pow_left₀ hJ.le h₁ 3) h₂ (by positivity) (by norm_num)).trans
    norm_num
  have h₄ := mul_le_of_le_one_left (show 0 ≤ exchangeJ U^3 * (4:ℝ)^d.toNat by positivity)
    (pow_le_one₀ he.1 he.2 (n := 2))
  have h₅ := (mul_le_of_le_one_right (show 0 ≤ ε^2 * (exchangeJ U^3 * (4:ℝ)^d.toNat) by positivity)
    (volume_budget d hp hR)).trans (h₄.trans h₃)
  apply le_trans (le_of_eq (by ring)) h₅

theorem tilt_cost (h : G.Ready U b c D) (hu : 16 ≤ U) (hR : 1 ≤ polaronR d U)
    (he : ε ∈ Set.Icc (0:ℝ) 1) (s : G.Record) :
    cost (d := d) U ε (G.tilt U b c D s) Finset.univ ≤ G.volumeCost U b c D s := by
  have hp := HubbardSurface.polaronR_pos d h.hu
  have hv : 0 ≤ G.volumeCost U b c D s :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (G.density_nn h s _ _) (pow_pos (G.positive_scale h.hu _) _).le
  have hh := mul_le_mul_of_nonneg_left (G.total_site h s)
    (show 0 ≤ ε^2 * exchangeJ U ^ 4 by positivity)
  have ht := mul_le_of_le_one_left hv (exchange_budget d hu hR he)
  simp only [cost,tilt,← Finset.sum_div]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (polaronR d U))]

end ExactHubbard.Layout
