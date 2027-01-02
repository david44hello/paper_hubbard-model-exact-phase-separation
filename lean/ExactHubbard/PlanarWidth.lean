-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarMesh
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb CellSurface FixedU.Marginal Coherent.PlanarCost
open WeakExchange.Exterior (root)
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable {U b c S ρ w δ τ η R a : ℝ}

def wallFlat := (2 * ((1800/2 + 2 * 1800^2 + 4 * 4^2) + 901) + 352 + step1ExConst2D) * weightFactor

def wallSlope := (2*step1ExConst2D + 1 + 3*(2+(kappaConst .d2+1))) * weightFactor

lemma wallSlope_pos : 0 < wallSlope := by
  have := step1ExConst2D_pos
  have := Sec1.kappaConst_pos .d2
  have := weightFactor_pos
  unfold wallSlope
  positivity

lemma planar_allowance {M : ℕ} {v : ℝ} (ha : 0 < a)
    (hU : 128*a ≤ rhoStarConst .d2 * U)
    (hf : 2 * (1584 * collarFactor .d2 (M-1)) ≤ a*R)
    (hs : 1 ≤ S) (hw : v ∈ Set.Icc S (S+1))
    (hb : 4 * wallFlat * activeFactor .d2 M ≤ a*S)
    (hd : 0 < δ) (hv : 4 * wallSlope * activeFactor .d2 M * δ * (S+1) ≤ a) :
    PlanarAllowance M a R U δ v := by
  refine ⟨hs.trans hw.1,hU,hf,?_⟩
  have hv' := zero_lt_one.trans_le (hs.trans hw.1)
  have hA : 0 < activeFactor .d2 M := by unfold activeFactor collarFactor; positivity
  have hC := wallSlope_pos
  have h₁ := (mul_le_mul_of_nonneg_left hw.2
    (by positivity : 0 ≤ 4*wallSlope*activeFactor .d2 M*δ)).trans hv
  have h₂ := hb.trans (mul_le_mul_of_nonneg_left hw.1 ha.le)
  rw [show planarWall δ v = wallSlope*δ*v^2+wallFlat by
    unfold planarWall reductionCost wallSlope wallFlat; ring]
  linarith only [mul_le_mul_of_nonneg_right h₁ hv'.le,h₂]

lemma planar_b_small (A : ℝ) (hc : 0 < c) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₁,
    ∀ w : ℝ, 1/b ≤ w → A*(1/w+b) ≤ priceTarget .d2 b c := by
  let D := Dim.d2
  let T := 2*(1+|A|)*61450*gridFactor D
  have hgrid := grid_factor_pos D
  have ht : 0 < T := by unfold T; positivity
  have hd := Sec1.dim_toReal_pos D
  refine ⟨(c/T)^D.toReal,by positivity,?_⟩
  intro b hb w hw
  have hq := hb.1
  have hw' := (one_div_pos.mpr hq).trans_le hw
  have hi : 1/w ≤ b := by rw [div_le_iff₀ hw']; exact (div_le_iff₀' hq).mp hw
  have h₁ := Real.rpow_le_rpow hq.le hb.2 (show 0 ≤ 1/D.toReal by positivity)
  rw [← Real.rpow_mul (div_pos hc ht).le,mul_one_div_cancel hd.ne',Real.rpow_one,
    le_div_iff₀ ht] at h₁
  have h₂ : T*b ≤ c*b^((D.toReal-1)/D.toReal) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (by positivity :
      0 ≤ b ^ ((D.toReal-1)/D.toReal)))
    rw [mul_comm _ T,mul_assoc T (b ^ (1/D.toReal)),← Real.rpow_add hq,← add_div,
      show 1+(D.toReal-1) = D.toReal by ring,div_self hd.ne',Real.rpow_one]
  have h₃ : A*(1/w+b) ≤ (1+|A|)*(2*b) :=
    mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
      (by linarith only [hi]) (by positivity) (by positivity)
  refine h₃.trans ?_
  rw [priceTarget,le_div_iff₀ (by norm_num : (0:ℝ) < 61450),le_div_iff₀ (grid_factor_pos .d2)]
  refine le_trans (le_of_eq ?_) h₂
  unfold T D
  ring

lemma planar_all_sides {M k : ℕ} (hu : 0 < U)
    (P : ∀ L : ℕ, [NeZero L] → Layout .d2 L → Prop)
    (h : ∀ q : ℕ, (q:ℝ)/polaronR .d2 U ∈ Set.Icc S (S+1) →
      CorrectPeriod (polaronR .d2 U) ρ q →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        ∀ G : Layout .d2 L, G.q = q → G.M = M → P L G) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ G : Layout .d2 L, G.Canonical → G.Suitable U S ρ M k → P L G := by
  let R := polaronR .d2 U
  let Q : Finset ℕ := (Finset.range (⌈(S+1)*R⌉₊+1)).filter
    fun (q : ℕ) => (q:ℝ)/R ∈ Set.Icc S (S+1) ∧ CorrectPeriod R ρ q
  have hh := (eventually_all_finset Q).mpr fun q hq =>
    h q (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
  filter_upwards [hh] with L hL
  intro inst he G _ hs
  have hc := hs.2.2.1
  rw [G.scale_base] at hc
  have hq : G.q ∈ Q := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),hc,hs.2.2.2.2.1⟩
    exact_mod_cast ((div_le_iff₀ (polaronR_pos .d2 hu)).mp hc.2).trans (Nat.le_ceil _)
  exact hL G.q hq he G.grid.divides G rfl hs.1

end ExactHubbard.Layout
