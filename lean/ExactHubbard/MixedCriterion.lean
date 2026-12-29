-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LeafCases
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

/-- The remaining comparison for normalized vectors with a nonempty
contour. The window on slopes and pressure can shrink with the base
side, before choosing the repulsion threshold. -/
def Mixed (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ ρ ∈ Set.Ioc (0:ℝ) (1/2),
  ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop,
    ∃ ζ ε₀ : ℝ, 0 < ζ ∧ 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, ∀ H : Contacts Z U b, Regime Z U ε b C₀ ζ H →
    ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ G : Layout d L, G.Canonical → G.Suitable U S ρ M k → G.MixedComparison H ε c c₅ δ

theorem cutoff_of_mixed (h : Mixed d) : CutoffLeaf d := by
  intro C₀ hC
  obtain ⟨b₀,c,hb₀,hc,hb⟩ := h C₀ hC
  refine ⟨min b₀ (1/16),c,lt_min hb₀ (by norm_num),hc,?_⟩
  intro b h
  have hb' : b ∈ Set.Ioc (0:ℝ) (1/16) := ⟨h.1,h.2.trans (min_le_right _ _)⟩
  obtain ⟨M,hM,ρ,hρ,hm⟩ := hb b ⟨h.1,h.2.trans (min_le_left _ _)⟩
  refine ⟨M,hM,ρ,hρ,?_⟩
  intro c₅ h₅
  filter_upwards [hm c₅ h₅,eventually_ge_atTop (1:ℝ)] with S hs hs'
  obtain ⟨ζ,ε₁,hz,h₁,hU⟩ := hs
  obtain ⟨ε₂,h₂,hR⟩ := regime d hC hb' hz
  refine ⟨min ε₁ ε₂,lt_min h₁ h₂,?_⟩
  filter_upwards [hU,hR,Layout.small_extra d M S h.1 hc] with U hmix hr hextra
  intro ε he Z hZ H k δ hδ
  have hreg := hr ε ⟨he.1,he.2.trans (min_le_right _ _)⟩ Z hZ H
  have hu : 4 ≤ U := by linarith only [hreg.large]
  have hm₁ := hreg.left.trans (Contacts.ordered (H := H) hb')
  have hp := price_floor hC hreg.small hZ hu hreg.cost hm₁ H.limit H.right hδ
  have hp' := price_floor hC hreg.small hZ hu hreg.cost hreg.left H.limit H.left hδ
  filter_upwards [hp,hp',hmix ε ⟨he.1,he.2.trans (min_le_left _ _)⟩ Z H hreg k δ hδ]
    with L hhi hlo htest
  intro inst hl G hg hgood
  have hMx : 1 ≤ G.M := by rw [hgood.1]; omega
  have ht := hgood.2.2.1
  rw [← hgood.1] at hextra
  exact G.leaf_cases hreg (hhi hl) (hlo hl) hMx ht.2 (hs'.trans ht.1) hextra
    (htest hl G hg hgood)

end ExactHubbard.Leaf

namespace ExactHubbard
open HubbardCoexistence

theorem main_of_mixed (h : ∀ d : Dim, Leaf.Mixed d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 :=
  section_one_of_leaf (fun d => Leaf.cutoff_of_mixed (h d))

end ExactHubbard
