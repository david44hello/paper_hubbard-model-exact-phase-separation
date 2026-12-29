-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MiddleCharge
public import ExactHubbard.ChosenScale
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {ν U t : ℝ} {P : Setup d ν} {W : Plan P U} {L : ℕ} [NeZero L]

def Setup.weight (P : Setup d ν) := P.c * P.b ^ ((d.toReal-1)/d.toReal) / 2

lemma Setup.weight_pos (P : Setup d ν) : 0 < P.weight := by
  have := P.hc
  have := P.hb.1
  unfold weight; positivity

lemma Setup.weight_le (P : Setup d ν) (W : Plan P U) :
    P.weight ≤ interface d P.b W.base P.c / 2 := by
  have hs : 1 ≤ W.base := (by linarith only [P.hs] : 1 ≤ P.S).trans W.hbase.1
  have hb := P.hb.1
  have := P.hc
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right
    (show 0 ≤ P.c * P.b ^ ((d.toReal-1)/d.toReal) by positivity)
    (one_le_pow₀ hs)) (by norm_num)

lemma Setup.small_loss (P : Setup d ν) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ ℓ ≥ t,
      3^d.toNat * 4 * Layout.fixedLoss P.D ℓ * ℓ^d.toNat ≤ ε * P.weight := by
  have h := Layout.exp_mul_pow_small (3^d.toNat*4*(3*P.D)) d.toNat (mul_pos he P.weight_pos)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with t ht
  intro ℓ hℓ
  unfold Layout.fixedLoss
  linarith only [hN ℓ (ht.trans hℓ)]

namespace Scale
variable (T : Scale W t)

def error (T : Scale W t) : ℝ := Layout.fixedLoss P.D T.ℓ

lemma error_pos : 0 < T.error := by
  have := P.hD
  unfold error Layout.fixedLoss
  positivity

def nearMin (T : Scale W t) (ψ : Vec d L) : Prop :=
  grand W.Z U W.H.a₀ W.H.m Finset.univ 0 ψ + W.H.p * volume d U L ≤
    T.error * volume d U L

def window (d : Dim) (ν ℓ : ℝ) := (1/2-ν/2) * (rhoStarConst d * ℓ^d.toNat)

def Events (T : Scale W t) (ψ : Vec d L) (z : V d L) :=
  eventMass ψ (smooth (d := d) (fun x => blockCutoff d L W.q T.Q z x ^ 2)
    (rhoStarConst d * T.ℓ^d.toNat / 2)) (window d ν T.ℓ)

lemma grid_events (he : 2*W.q ≤ L)
    {G : Layout d L} (hg : G.Canonical) (hs : G.Suitable U P.S P.ρ P.M T.k)
    (hq : G.q = W.q) (hbase : G.scale U 0 = W.base) (hside : G.sideAt T.k = T.Q)
    (hℓ : G.scale U T.k = T.ℓ) {ε : ℝ}
    (hcost : 3^d.toNat * 4 * T.error * T.ℓ^d.toNat ≤ ε * P.weight)
    (hall : G.AllBound W.H P.c P.c₅ T.error T.error)
    {ψ : Vec d L} (hn : ‖ψ‖ = 1) (hm : T.nearMin ψ) :
    ∑ z ∈ corners d L T.Q, T.Events ψ z ≤ (corners d L T.Q).card * ε := by
  have hk := hs.2.1
  have hk' : 0 < G.k := hk.symm ▸ T.hk
  have hb : P.b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨P.hb.1,P.hb.2.trans (by norm_num)⟩
  have htop : G.topMass U = rhoStarConst d * T.ℓ^d.toNat := by rw [Layout.topMass,hk,hℓ]
  have hw : window d ν T.ℓ ≤ (1/2-3*P.b)*G.topMass U := by
    unfold window
    rw [← htop]
    exact mul_le_mul_of_nonneg_right (by linarith only [P.hν,P.hb.1]) (G.top_mass_pos W.pos).le
  have hM : 20 ≤ G.M := by rw [hs.1]; exact P.hM
  have hml := hs.2.2.2.2.2 (by omega)
  rw [← hs.1] at hml
  have h₁ := G.count_events W.pos hb hk' hM hml P.c₅ ψ hw
  have hz : G.centers G.k = corners d L T.Q := by rw [Layout.centers,hk,hside]
  have h₂ : ∑ z ∈ corners d L T.Q, T.Events ψ z ≤ 3^d.toNat * G.expectedPay U P.b P.c₅ ψ := by
    rw [← hz]
    apply le_trans _ h₁
    refine le_of_eq (Finset.sum_congr rfl fun z h => ?_)
    have heq : G.χsq G.k z = fun x => blockCutoff d L W.q T.Q z x ^ 2 := by
      funext x
      rw [G.cutoff_eq hg (by rwa [hq]) le_rfl h,hq,hk,hside]
    rw [heq,htop]; rfl
  have h₃ := hall ψ hn
  rw [hbase,W.zero,zero_mul,zero_add] at h₃
  have hnn : 0 ≤ G.expectedPay U P.b P.c₅ ψ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (G.pay_nonneg _ _ _ _)
  have hl := (mul_le_mul_of_nonneg_right (P.weight_le W) hnn).trans h₃
  have h₄ : P.weight * G.expectedPay U P.b P.c₅ ψ ≤ 4 * T.error * volume d U L := by
    unfold nearMin at hm
    linarith only [hl,hm]
  have hv := G.whole_volume U (le_refl G.k)
  rw [hz,hk,hℓ] at hv
  rw [← hv] at h₄
  apply le_of_mul_le_mul_left _ P.weight_pos
  linarith only [mul_le_mul_of_nonneg_left h₂ P.weight_pos.le,
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (3:ℝ)^d.toNat by positivity),
    mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) (corners d L T.Q).card)]

theorem compatible_events {ε : ℝ} (hcost : ∀ ℓ ≥ t,
    3^d.toNat * 4 * Layout.fixedLoss P.D ℓ * ℓ^d.toNat ≤ ε * P.weight) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → T.Q ∣ L →
      ∀ ψ : Vec d L, ‖ψ‖ = 1 → T.nearMin ψ →
      ∑ z ∈ corners d L T.Q, T.Events ψ z ≤ (corners d L T.Q).card * ε := by
  filter_upwards [W.aggregate T.k _ T.error_pos,eventually_ge_atTop (2*W.q)]
    with L ha hl
  intro inst he hd ψ hn hm
  obtain ⟨G,hg,hs,hq,hbase,hside,hℓ⟩ := T.layout hl hd
  have h := ha he G hg hs
  rw [hℓ] at h
  exact T.grid_events hl hg hs hq hbase hside hℓ (hcost _ T.size.1) h hn hm

end Scale

end ExactHubbard.Space
