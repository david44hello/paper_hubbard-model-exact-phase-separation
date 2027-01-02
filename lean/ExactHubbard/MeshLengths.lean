-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeshTheorem
public import WeakExchange.ExteriorPeriods
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb CellSurface FixedU.Marginal
open WeakExchange.Exterior (root readings)
open CrudeApply (pathConst)
open HubbardCoexistence.Phys.Plaquette
variable {U b c S ρ w : ℝ}

lemma mesh_aperture :
    ∃ ς : ℝ, 0 < ς ∧ ς < 1 ∧ pathConst .d3 * ς ≤ 1/2 ∧
      ((24 * (Dim.d3.toNat:ℝ) + 4) * 21 + 2) * ς ≤ 1/4 := by
  have hc := CrudeApply.three_le_pathConst .d3
  have hp : 0 < pathConst .d3 := by linarith
  refine ⟨min (1/10000) ((1/2)/pathConst .d3),by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_,?_⟩
  · exact (le_div_iff₀' hp).mp (min_le_right _ _)
  · norm_num [Dim.toNat]
    linarith only [min_le_left ((1:ℝ)/10000) ((1/2)/pathConst .d3)]

lemma mesh_lengths (hw : 24 ≤ w) :
    ∀ᶠ R : ℝ in atTop, w^2 ≤ (Exterior.side R:ℝ) ∧ (2*(Exterior.side R:ℝ)+6)*w ≤ R := by
  have hw' : 0 < w := by linarith
  filter_upwards [eventually_ge_atTop (0:ℝ), Exterior.root_grows.eventually_ge_atTop (w^2)]
    with R hr ht
  let t := Exterior.root R
  have ht1 : 1 ≤ t := by unfold t; nlinarith
  have h1 : 1 ≤ t^9 := one_le_pow₀ ht1
  obtain ⟨hlo,hhi⟩ := Exterior.ceil_bounds ht1 9
  change (Exterior.side R:ℝ) ≤ 2*t^9 at hhi
  have ht9 : t ≤ t^9 := by simpa using Exterior.power_drop ht1 (by decide : 1 ≤ 9)
  refine ⟨ht.trans (ht9.trans hlo),?_⟩
  have ht10 : 10*w ≤ t := by unfold t; nlinarith
  calc
    _ ≤ 10*t^9*w := mul_le_mul_of_nonneg_right (by linarith only [hhi,h1]) hw'.le
    _ = t^9*(10*w) := by ring
    _ ≤ t^9*t := mul_le_mul_of_nonneg_left ht10 (by linarith)
    _ = t^10 := by ring
    _ ≤ t^20 := Exterior.power_drop ht1 (by decide)
    _ = R := Exterior.root_pow hr

lemma mesh_small (A : ℝ) (hc : 0 < c) :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ b ∈ Set.Ioc (0:ℝ) b₁,
    ∀ w : ℝ, 1/b ≤ w → A*(1/w+b) ≤ priceTarget .d3 b c := by
  let D := Dim.d3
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
  rw [priceTarget,le_div_iff₀ (by norm_num : (0:ℝ) < 61450),le_div_iff₀ (grid_factor_pos .d3)]
  refine le_trans (le_of_eq ?_) h₂
  unfold T D
  ring

lemma all_sides {M k : ℕ} (hu : 0 < U)
    (P : ∀ L : ℕ, [NeZero L] → Layout .d3 L → Prop)
    (h : ∀ q : ℕ, (q:ℝ)/polaronR .d3 U ∈ Set.Icc S (S+1) →
      CorrectPeriod (polaronR .d3 U) ρ q →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
        ∀ G : Layout .d3 L, G.q = q → G.M = M → P L G) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      ∀ G : Layout .d3 L, G.Canonical → G.Suitable U S ρ M k → P L G := by
  let R := polaronR .d3 U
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
    exact_mod_cast ((div_le_iff₀ (polaronR_pos .d3 hu)).mp hc.2).trans (Nat.le_ceil _)
  exact hL G.q hq he G.grid.divides G rfl hs.1

end ExactHubbard.Layout
