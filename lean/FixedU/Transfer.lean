-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FixedU.Endpoint
public import FixedU.Potential
import Mathlib

@[expose] public section
noncomputable section
namespace FixedU
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange

open HubbardSurface

/-- Thermodynamic convergence in all sectors at large U. -/
def LimitLaw (d : Dim) : Prop :=
  ∀ᶠ U : ℝ in atTop, HasLimit d (hubExcess d U) (hubEnergy d U)

/-- The uncentered energy. The shift is constant on each electron sector. -/
def rawH (d : Dim) (L : ℕ) [NeZero L] (U : ℝ) (h : ℕ) :=
  torusE d L U h - U / 2 * (h : ℝ)

/-- The finite-sector comparison furnished by the effective-model lemmas. -/
def SectorComparison (d : Dim) (U : ℝ) (Z : Perturbation d) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ h ≤ torusSites d L,
      |rawH d L U h - Z.F (exchangeJ U) L h| ≤ torusSites d L * remainder U

def ReductionLaw (d : Dim) : Prop :=
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ U : ℝ in atTop,
    ∃ Z : Perturbation d, Z.Admissible (exchangeJ U) C₀ ε ∧ SectorComparison d U Z

lemma excess_gap {d : Dim} {U : ℝ} {Z : Perturbation d} (hc : SectorComparison d U Z) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → ∀ h ≤ torusSites d L,
      |hubExcess d U L h - Z.excess (exchangeJ U) L h| ≤ 2 * remainder U := by
  filter_upwards [hc] with L hl
  intro inst hL h hh
  have hn : 0 < (torusSites d L : ℝ) := by
    have := NeZero.pos L
    unfold torusSites
    positivity
  have hp := abs_le.mp (hl hL h hh)
  have h0 := abs_le.mp (hl hL 0 (Nat.zero_le _))
  rw [hubExcess_eq, Perturbation.excess, dite_eq_right (NeZero.ne L), ← sub_div,
    abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_le]
  unfold torusX HubbardCoexistence.excessX HubbardCoexistence.excessY
  unfold rawH at hp h0
  push_cast at h0
  constructor <;> linarith only [hp.1,hp.2,h0.1,h0.2]

theorem transfer_limit {d : Dim} {U : ℝ} {Z : Perturbation d} {e : ℝ → ℝ}
    (hc : SectorComparison d U Z) (he : HasLimit d (Z.excess (exchangeJ U)) e)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0:ℝ) 1) :
    |hubEnergy d U δ - e δ| ≤ 2 * remainder U := by
  have hm := he δ hδ side (rounded d δ)
    (fun n => ⟨side_size n, rounded_le d hδ n⟩) side_top (density_rounded d hδ.1)
  apply envelope_bound _ _ (fun _ => 2 * remainder U) _ _ tendsto_const_nhds hm
  filter_upwards [side_top.eventually (excess_gap hc)] with n hn
  exact hn (side_size n) _ (rounded_le d hδ n)

theorem exponent_top : Tendsto exponent atTop atTop :=
  tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 12)

theorem error_decay (p : ℝ) :
    Tendsto (fun U => U ^ p * tolerance U) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (12*p) 1 one_pos).comp exponent_top
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with U hu
  simp only [Function.comp_apply, tolerance, exponent, ← Real.rpow_mul hu.le,
    show (1:ℝ) / 12 * (12*p) = p by ring, neg_mul, one_mul]

theorem error_small :
    ∀ᶠ U : ℝ in atTop, 2 * remainder U ≤ tolerance U := by
  filter_upwards [exponent_top.eventually_ge_atTop 1] with U hu
  unfold remainder tolerance
  have h := Real.add_one_le_exp (2 * exponent U)
  have hp : (2:ℝ) ≤ Real.exp (2 * exponent U) := by linarith
  apply (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans
  rw [← Real.exp_add, show 2 * exponent U + -3 * exponent U = -exponent U by ring]

theorem edge_small (d : Dim) {ν : ℝ} (_hn : 0 < ν) (hn' : ν < 1) :
    ∀ᶠ U : ℝ in atTop, edge d U ν ∈ Set.Icc (0:ℝ) 1 := by
  have hc := mul_pos (sub_pos.mpr hn') (Sec1.rhoStarConst_pos d)
  exact small_exchange.eventually (density_small d hc)

def GoodSlope (d : Dim) (ν U m : ℝ) : Prop :=
  ∀ δ ∈ Set.Icc (0:ℝ) (edge d U ν), |hubEnergy d U δ - m * δ| ≤ tolerance U

theorem slopes_exist (d : Dim) (hr : ReductionLaw d) (hs : StableLaw d)
    {ν : ℝ} (hn : 0 < ν) (hn' : ν < 1) :
    ∀ᶠ U : ℝ in atTop, ∃ m, GoodSlope d ν U m := by
  obtain ⟨C,hC,hr⟩ := hr
  obtain ⟨j,ε,hj,he,hs⟩ := hs ν C hn hn' hC
  have hsmall : ∀ᶠ J : ℝ in 𝓝[>] 0, J < j := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hj)
  filter_upwards [hr ε he, small_exchange.eventually hsmall, eventually_gt_atTop (0:ℝ),
      error_small, edge_small d hn hn'] with U hu huj hp herr hcut
  obtain ⟨Z,hZ,hc⟩ := hu
  obtain ⟨e,m,hl,hm⟩ := hs (exchangeJ U) (div_pos (by norm_num) hp) huj.le Z hZ
  refine ⟨m, fun δ hδ => ?_⟩
  rw [← hm δ hδ]
  exact (transfer_limit hc hl ⟨hδ.1, hδ.2.trans hcut.2⟩).trans herr

end FixedU
