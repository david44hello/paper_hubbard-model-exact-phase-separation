-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LowProof
public import ExactHubbard.SpatialProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {L : ℕ} [NeZero L] {Z : Interaction d} {U C₀ ε a₀ μ ρ δ b ζ : ℝ} {e : ℝ → ℝ}

/-- The same pressure estimate holds after tilting any set of sites.
The size threshold precedes the choice of the tilt. -/
def PriceFloor (Z : Interaction d) (U ε a₀ μ p δ : ℝ) (L : ℕ) [NeZero L] :=
  ∀ κ : V d L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ ψ : Vec d L, ‖ψ‖ = 1 →
    -p * volume d U L - cost (d := d) U ε κ Finset.univ - δ * volume d U L ≤
      grand Z U a₀ μ Finset.univ κ ψ

theorem price_floor (hC : 0 < C₀) (he : ε ∈ Set.Icc (0:ℝ) 1) (hZ : Z.Bounds U C₀ ε)
    (hu : 4 ≤ U) (hcost : 4*Remove.allowance d C₀ ≤ U) (hμ : 0 ≤ μ)
    (hlim : Z.Limit U a₀ e) (hs : supportLine (domain d U) e ρ μ) (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
      PriceFloor Z U ε a₀ μ (μ*ρ-e ρ) δ L := by
  have hp : 0 < U := by linarith
  filter_upwards [hZ.2.2,floor d Z U a₀ e ρ μ δ hp hlim hs hδ] with L hA hL
  intro inst hl κ hk ψ hn
  obtain ⟨p,hlo,χ,hχ,hg⟩ := Low.exists_lowest d Z hp a₀ μ L
  have h := Remove.few_mixed d hC hu hcost he (hA hl) hμ hlo κ hk (Pure (d := d) ψ hn)
  change _ ≤ ∑ _i : Fin 1, grand Z U a₀ μ Finset.univ κ ψ at h
  rw [Fin.sum_univ_one] at h
  linarith only [h,hg,hL hl χ hχ]

structure Regime (Z : Interaction d) (U ε b C₀ ζ : ℝ) (H : Contacts Z U b) : Prop where
  large : 24 ≤ U
  cost : 4 * Remove.allowance d C₀ ≤ U
  radius : 1 ≤ polaronR d U
  positive : 0 < C₀
  small : ε ∈ Set.Icc (0:ℝ) 1
  density : b ∈ Set.Ioc (0:ℝ) (1/16)
  bounds : Z.Bounds U C₀ ε
  left : 0 ≤ H.m'
  right : H.m ≤ kappaConst d + 1
  slope : |H.m-kappaConst d| ≤ ζ
  gap : H.m-H.m' ≤ ζ
  pressure : H.p ∈ Set.Icc (0:ℝ) ζ

theorem regime (d : Dim) (hC : 0 < C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16)) (hz : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
      ∀ Z : Interaction d, Z.Bounds U C₀ ε → ∀ H : Contacts Z U b, Regime Z U ε b C₀ ζ H := by
  let t := min (ζ/2) (min (kappaConst d) 1)
  have ht : 0 < t := lt_min (half_pos hz) (lt_min (Sec1.kappaConst_pos d) zero_lt_one)
  obtain ⟨ε₀,hε,h⟩ := slopes (d := d) hC.le hb ht
  refine ⟨min ε₀ 1,lt_min hε zero_lt_one,?_⟩
  filter_upwards [h,eventually_ge_atTop (24:ℝ),eventually_ge_atTop (4*Remove.allowance d C₀),
    (Layout.radii d).eventually_ge_atTop 1] with U hU hu hc hr
  intro ε he Z hZ H
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hU ε ⟨he.1,he.2.trans (min_le_left _ _)⟩ Z hZ H
  have ha : t ≤ ζ/2 := min_le_left _ _
  have hq : t ≤ kappaConst d := (min_le_right _ _).trans (min_le_left _ _)
  have ht' : t ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨hu,hc,hr,hC,⟨he.1,he.2.trans (min_le_right _ _)⟩,hb,hZ,
    by linarith only [hq,(abs_le.mp h₂).1],by linarith only [ht',(abs_le.mp h₁).2],
    h₁.trans (by linarith),by linarith only [ha,(abs_le.mp h₁).2,(abs_le.mp h₂).1],
    h₃,h₄.trans (by linarith)⟩

end ExactHubbard.Leaf
