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

variable {U b c D S : ℝ} {Z : Interaction d} {ε C₀ : ℝ}

lemma large_room (hg : G.growth U) (hs : (G.M:ℝ)+2 ≤ G.scale U 0)
    (hk : G.k ≠ 0) : G.M+2 ≤ G.mult 1 := by
  have hp : 1 ≤ G.scale U 0 := by linarith [Nat.cast_nonneg (α := ℝ) G.M]
  have he : G.scale U 1 = G.mult 1 * G.scale U 0 := by
    rw [scale,scale,sideAt,sideAt,G.base,one_mul,Nat.cast_mul,mul_div_assoc]
  have h := (pow_le_pow_right₀ hp (by decide : 2 ≤ (10:ℕ))).trans (hg 0 (by omega)).1
  rw [he,sq] at h
  have hh := hs.trans (le_of_mul_le_mul_right h (zero_lt_one.trans_le hp))
  exact_mod_cast hh

lemma radii (d : Dim) :
    Tendsto (polaronR d) atTop atTop := by
  have h := (size_large d).comp small_exchange
  exact h.congr fun U => by
    change polaronR d (4 / exchangeJ U) = _
    rw [show 4 / exchangeJ U = U from exchange_of_inverse U]

lemma fine_budget (hu : 0 < U) (hb : 0 < b) (hc : 0 < c) (hR : 9 ≤ polaronR d U)
    (hs : 2 ≤ S) (hl : breakScale d b < S)
    (hcst : 32 * 4^d.toNat * (S+1)^d.toNat / (c*b/16) ≤ polaronR d U ^ 2)
    (hA : Z.BoundsAt U C₀ ε L) (he : ε ≤ 1)
    (hcan : G.Canonical) (h : G.scale U 0 ∈ Set.Icc S (S+1)) : G.FineBound Z U b c := by
  intro a ha X hx low
  have h₀ := (one_le_two.trans hs).trans h.1
  apply (G.fine_cost hu hb h₀ (hl.trans_le h.1) hR ha hcan hx hA he low).trans
  apply le_trans _ (G.base_rate hu hb hc h₀ a X)
  rw [div_le_iff₀ (by positivity),mul_comm (c*b/16)]
  apply le_trans _ ((div_le_iff₀ (show 0 < c*b/16 by positivity)).mp hcst)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (G.positive_scale hu 0).le h.2 _)
    (by positivity)

lemma ready_scales (d : Dim) {M : ℕ} (hM : 20 ≤ M)
    (hb : b ∈ Set.Ioc (0:ℝ) (1/8)) (hc : c ∈ Set.Ioc (0:ℝ) 1) (hd : 0 < D) :
    ∀ᶠ S : ℝ in atTop, ∀ U : ℝ, 0 < U → ∀ L : ℕ, ∀ [NeZero L], ∀ G : Layout d L,
      G.M = M → S ≤ G.scale U 0 → G.growth U → G.Ready U b c D := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop ((M:ℝ)+2),
    noise_sq_le (d := d) hb.1 hc.1,chain_decay (d := d) (by norm_num : (0:ℝ) < 3) d.toNat]
    with S hs hr hn he
  intro U hu L inst G hG h hg
  refine ⟨hu,hb,hc,hd,hs.trans h,hg,hG.symm ▸ hM,G.large_room hg (by rw [hG]; exact hr.trans h),
    ?_,hn U L G h hg⟩
  intro i hi
  have ht := hn U L G h hg i hi.le
  have hp := pow_pos (G.positive_scale hu (i+1)) d.toNat
  exact (mul_le_mul_of_nonneg_right ht hp.le).trans
    ((he U L G h hg i hi).trans (pow_le_one₀ (by norm_num) (by norm_num)))

end ExactHubbard.Layout
