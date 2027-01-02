-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ScaledSector
public import ExactHubbard.Physical
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {C₀ c ζ U : ℝ}

def LinearEstimate (d : Dim) (C₀ U ε c ζ : ℝ) :=
  ∀ Z : Interaction d,
    (∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → CostAt Z U C₀ ε L) →
    ∀ a₀ e, Z.Limit U a₀ e → |e c - kappaConst d * c| ≤ ζ*c

lemma density_rescale (d : Dim) (hu : 0 < U) :
    exchangeJ U ^ densExp d * polaronR d U ^ d.toNat = 1 := by
  have hr := polaronR_pos d hu
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hd : d.toReal = (d.toNat : ℝ) := by cases d <;> norm_num [Dim.toNat,Dim.toReal]
  rw [← length_vol d hj,show 4 / exchangeJ U = U from exchange_of_inverse U,
    Real.rpow_neg hr.le,hd,Real.rpow_natCast,inv_mul_cancel₀ (pow_pos hr _).ne']

theorem linear_estimate (hC : 0 ≤ C₀) (hc : 0 < c) (hc' : c ≤ rhoStarConst d)
    (hz : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
      LinearEstimate d C₀ U ε c ζ := by
  have hzero : Tendsto exchangeJ atTop (𝓝 (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mp small_exchange |>.1
  have hlim := (hzero.rpow_const (Or.inr (dens_pos d).le)).const_mul (shortFactor d C₀)
  rw [Real.zero_rpow (dens_pos d).ne',mul_zero] at hlim
  refine ⟨ζ*c/8,by positivity,?_⟩
  filter_upwards [budget d C₀,small_exchange.eventually (density_small d hc),
    small_exchange.eventually (energy_near_linear d hc hc' (half_pos hz)),
    hlim.eventually (gt_mem_nhds (show 0 < ζ/4 by positivity))]
    with U hu hd he hsmall
  intro ε hε Z hco a₀ e hE
  have hp : 0 < U := by linarith only [hu.1]
  have hj : 0 < exchangeJ U := by unfold exchangeJ; positivity
  have hh := compare_limit hu hC hco hE hd
  rw [mul_assoc c,density_rescale d hp,mul_one] at hh
  apply (abs_sub_le _ (energy d (exchangeJ U) (c * exchangeJ U ^ densExp d) / exchangeJ U) _).trans
  have h₁ : |energy d (exchangeJ U) (c * exchangeJ U ^ densExp d) / exchangeJ U -
      kappaConst d*c| ≤ ζ/2*c := by
    have hl := (div_le_iff₀ hj).mpr he
    rwa [← abs_of_pos hj,← abs_div,abs_of_pos hj,sub_div,mul_div_cancel_right₀ _ hj.ne'] at hl
  have h₂ : shortFactor d C₀ * exchangeJ U ^ densExp d < ζ/4 := hsmall
  linarith only [h₁,hh,mul_le_mul_of_nonneg_right h₂.le hc.le,hε.2]

end ExactHubbard.Leaf
