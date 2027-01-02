-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.EdgeGap
public import RegistryChallenge
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface
variable {d : Dim}

def maximalAt (d : Dim) (U a b : ℝ) :=
  Largest (hubEnergy d U) (critical d U / 2) a b

lemma large_segment (h : ExactLaw d) :
    ∀ᶠ U : ℝ in atTop, ∃ a b, maximalAt d U a b := by
  filter_upwards [h (1/4) (by norm_num) (by norm_num), critical_eventually d,
    eventually_gt_atTop (0:ℝ)] with U hu hc hp
  have h₀ := hc.1
  have h₁ := hc.2
  apply largest_exists (convexOn_hubEnergy d hp hu.1) (continuousOn_hubEnergy hu.1) _ _ _ _ hu.2
  all_goals linarith

lemma within_largest {a b : ℝ → ℝ}
    (h : ExactLaw d) (hmax : ∀ᶠ U in atTop, maximalAt d U (a U) (b U))
    {ν : ℝ} (hn : 0 < ν) (hn' : ν < 1/2) :
    ∀ᶠ U : ℝ in atTop, polaronR d U ^ d.toReal * a U ≤ ν * rhoStarConst d ∧
      (1-ν)*rhoStarConst d ≤ polaronR d U ^ d.toReal * b U := by
  filter_upwards [h ν hn hn', critical_eventually d, hmax, eventually_gt_atTop (0:ℝ)]
    with U hu hc hm hp
  have h₀ := hc.1
  have h₁ := hc.2
  obtain ⟨_,_,_,_,_,hmem⟩ := hm
  have hleft := mul_lt_mul_of_pos_right hn' h₀
  obtain ⟨hl,hr⟩ := hmem _ _ (mul_pos hn h₀).le (by linarith) (by linarith)
    ((mul_le_of_le_one_left h₀.le (by linarith)).trans h₁) hu.2
  have hh := HubbardSurface.polaronR_pos d hp
  have hD : 0 < polaronR d U ^ d.toReal := by positivity
  have heq : critical d U * polaronR d U ^ d.toReal = rhoStarConst d := by
    rw [show d.toReal = (d.toNat:ℝ) by cases d <;> norm_num [Dim.toReal, Dim.toNat],
      Real.rpow_natCast]
    exact scaling d hp
  have hx := mul_le_mul_of_nonneg_right hl hD.le
  have hy := mul_le_mul_of_nonneg_right hr hD.le
  rw [mul_assoc ν, heq, mul_comm (a U)] at hx
  rw [mul_assoc (1-ν), heq, mul_comm (b U)] at hy
  exact ⟨hx,hy⟩

lemma upper_limit_bound {a b : ℝ → ℝ}
    (hmax : ∀ᶠ U in atTop, maximalAt d U (a U) (b U))
    {c : ℝ} (hc : rhoStarConst d < c) :
    ∀ᶠ U : ℝ in atTop, polaronR d U ^ d.toReal * b U < c := by
  filter_upwards [no_extension d hc, hmax, eventually_gt_atTop (0:ℝ)]
    with U hg hm hp
  have hR := HubbardSurface.polaronR_pos d hp
  have hD : 0 < polaronR d U ^ d.toReal := by positivity
  obtain ⟨_,hl,_,_,⟨m,p,hs⟩,_⟩ := hm
  by_contra! hb
  apply hg
  refine ⟨m,p,fun x hx => hs x ⟨hl.trans hx.1, hx.2.trans ?_⟩⟩
  rwa [Real.rpow_neg hR.le, ← div_eq_mul_inv, div_le_iff₀ hD, mul_comm (b U)]

lemma small_deficit {r ε : ℝ} (hr : 0 < r) (he : 0 < ε) :
    ∃ ν ∈ Set.Ioo (0:ℝ) (1/2), ν*r < ε := by
  obtain ⟨ν,hν,hu⟩ := exists_between (lt_min (by norm_num : (0:ℝ)<1/2) (div_pos he hr))
  exact ⟨ν,⟨hν,hu.trans_le (min_le_left _ _)⟩,
    (lt_div_iff₀ hr).mp (hu.trans_le (min_le_right _ _))⟩

theorem ends_of_exact (h : ExactLaw d) : EndsLaw d := by
  have hr := Sec1.rhoStarConst_pos d
  have hex : ∀ U : ℝ, ∃ a b, (∃ l r, maximalAt d U l r) → maximalAt d U a b := by
    intro U
    by_cases hh : ∃ l r, maximalAt d U l r
    · obtain ⟨l,r,hlr⟩ := hh
      exact ⟨l,r,fun _ => hlr⟩
    · exact ⟨0,0,fun ht => (hh ht).elim⟩
  choose a b hab using hex
  have hm : ∀ᶠ U in atTop, maximalAt d U (a U) (b U) :=
    (large_segment h).mono fun U hu => hab U hu
  refine ⟨a,b,?_,tendsto_order.2 ⟨?_,?_⟩,tendsto_order.2 ⟨?_,?_⟩⟩
  · filter_upwards [hm, eventually_gt_atTop (0:ℝ)] with U hu hp
    exact ⟨thermoH d U hp,hu⟩
  · intro c hc
    filter_upwards [hm, eventually_gt_atTop (0:ℝ)] with U hu hp
    have hR := HubbardSurface.polaronR_pos d hp
    exact hc.trans_le (mul_nonneg (by positivity) hu.1)
  · intro c hc
    obtain ⟨ν,hν,hc'⟩ := small_deficit hr hc
    exact (within_largest h hm hν.1 hν.2).mono fun _ hu => hu.1.trans_lt hc'
  · intro c hc
    obtain ⟨ν,hν,hc'⟩ := small_deficit hr (sub_pos.mpr hc)
    filter_upwards [within_largest h hm hν.1 hν.2] with U hu
    exact lt_of_lt_of_le (by linarith) hu.2
  · exact fun _ hc => upper_limit_bound hm hc

theorem corollary_of_main (h : theorem_1_1) : corollary_1_2 :=
  fun d => ends_of_exact (h d)

end ExactHubbard
