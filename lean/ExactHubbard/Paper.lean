-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ThermoProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface
variable {d : Dim}

theorem cutoff_aggregate (hc : CutoffChain d) (hl : CutoffLeaf d) :
    CutoffAll d := by
  intro C₀ hC
  obtain ⟨bc,hbc,chain⟩ := hc C₀ hC
  obtain ⟨bl,c,hbl,hc',leaf⟩ := hl C₀ hC
  refine ⟨min bc bl,c,lt_min hbc hbl,hc',?_⟩
  intro b hb
  obtain ⟨a,ha⟩ := chain b ⟨hb.1,hb.2.trans (min_le_left _ _)⟩
  obtain ⟨M,hM,ρ,hρ,hS⟩ := leaf b ⟨hb.1,hb.2.trans (min_le_right _ _)⟩
  let c₄ := c * b ^ ((d.toReal-1)/d.toReal) / 4
  have hb' := hb.1
  have h₄ : 0 < c₄ := by unfold c₄; positivity
  obtain ⟨c',hc'',hcS⟩ := ha M hM c₄ h₄
  let c₅ := min c' 1
  have h₅ : 0 < c₅ := lt_min hc'' zero_lt_one
  refine ⟨M,hM,c₅,⟨h₅,min_le_right _ _⟩,ρ,hρ,a c₅,?_⟩
  filter_upwards [hcS c₅ ⟨h₅,min_le_left _ _⟩, hS c₅ ⟨h₅,min_le_right _ _⟩] with S hA hB
  obtain ⟨e,he,hU⟩ := hB
  refine ⟨hA.1,min e 1,lt_min he zero_lt_one,?_⟩
  filter_upwards [hA.2,hU] with U hC' hL'
  intro ε hε Z hZ H k δ hd
  filter_upwards [hZ.2.2,hL' ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ Z hZ H k δ hd]
    with L hbnd hleaf
  intro inst heven G hcanon hg
  have hch := hC' ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ Z L heven.2
    (hbnd heven) G hcanon hg.1 hg.2.2.1 hg.2.2.2.1
  rw [hg.2.1] at hch
  exact G.aggregate H (hleaf heven G hcanon hg) (hch _ _)


theorem paper_9_1 (hc : cutoff_5_3) (hl : cutoff_8_1) : cutoff_9_1 :=
  fun d => cutoff_aggregate (hc d) (hl d)

theorem paper_9_2 (h : cutoff_9_1) : proposition_9_2 :=
  fun d => affine_of_cutoff (h d) (thermodynamics d) (sector_tests d)

theorem paper_energy (chain : cutoff_5_3) (leaf : cutoff_8_1) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_4 := by
  have h := paper_9_2 (paper_9_1 chain leaf)
  have ha := main_of_affinity h
  exact ⟨ha,corollary_of_main ha,stability_of_affinity h⟩

theorem paper_results (chain : cutoff_5_3) (leaf : cutoff_8_1)
    (space : ∀ d : Dim, SmoothScales d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 := by
  obtain ⟨ha,he,hs⟩ := paper_energy chain leaf
  exact ⟨ha,he,spatial_conclusion space,hs⟩

end ExactHubbard
