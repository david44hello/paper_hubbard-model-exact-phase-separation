-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RadiusGain
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Layout

/-- The comparison still to prove at one radius. Its neighborhood
width is selected after the constants in front of the boundary charges. -/
def FixedRadius (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ K γ : ℝ, 0 < K ∧ 0 < γ ∧
  ∀ M : ℕ, 20 ≤ M → ∃ ρ ∈ Set.Ioc (0:ℝ) (1/2),
  ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop,
    ∃ ζ ε₀ : ℝ, 0 < ζ ∧ 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, ∀ H : Contacts Z U b, Regime Z U ε b C₀ ζ H →
    ∀ hu : 0 < U, ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop,
    ∀ [NeZero L], IsEvenTorusSize L → ∀ G : Layout d L, G.Canonical →
      G.Suitable U S ρ M k → G.AtRadius H ε c c₅ δ (priceTarget d b c) K γ hu

theorem dense_of_fixed (h : FixedRadius d) : DenseGain d := by
  intro C₀ hC₀
  obtain ⟨b₀,c,hb₀,hc,hb⟩ := h C₀ hC₀
  refine ⟨b₀,c,hb₀,hc,?_⟩
  intro b hsmall
  obtain ⟨K,γ,hK,hγ,hcut⟩ := hb b hsmall
  obtain ⟨M,hM,ht⟩ := choose_radius_range d hsmall.1 hc K hK
  obtain ⟨ρ,hρ,hS⟩ := hcut M hM
  have hp : 0 ≤ priceTarget d b c := by
    have := grid_factor_pos d
    have := hsmall.1
    unfold priceTarget; positivity
  refine ⟨M,hM,ρ,hρ,?_⟩
  intro c₅ h₅
  filter_upwards [hS c₅ h₅,eventually_ge_atTop (147456*K/γ)] with S hs hs'
  obtain ⟨ζ,ε₀,hζ,hε,hg⟩ := hs
  refine ⟨ζ,ε₀,hζ,hε,?_⟩
  filter_upwards [hg] with U hu
  intro ε he Z H hr hp' k δ hd
  filter_upwards [hu ε he Z H hr hp' k δ hd] with L hl
  intro inst hev G hcan hgood
  have hs₁ := (div_le_iff₀ hγ).mp (hs'.trans hgood.2.2.1.1)
  rw [mul_comm _ γ] at hs₁
  rw [← hgood.1] at ht hM
  exact G.gain_of_radius hp' hM hK.le hγ.le hp hs₁ ht (hl hev G hcan hgood)

theorem main_of_fixed_radius (h : ∀ d : Dim, FixedRadius d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 :=
  main_of_dense_gain fun d => dense_of_fixed (h d)

end ExactHubbard.Leaf
