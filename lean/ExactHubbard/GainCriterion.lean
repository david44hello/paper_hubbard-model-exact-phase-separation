-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GainTransfer
public import ExactHubbard.SmallPhase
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

/-- Dense-side and one-hole comparison still needed after the exact
low-phase contribution, clearing and contour projection are accounted for. -/
def DenseGain (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
  ∀ b ∈ Set.Ioc (0:ℝ) b₀, ∃ M : ℕ, 20 ≤ M ∧ ∃ ρ ∈ Set.Ioc (0:ℝ) (1/2),
  ∀ c₅ ∈ Set.Ioc (0:ℝ) 1, ∀ᶠ S : ℝ in atTop,
    ∃ ζ ε₀ : ℝ, 0 < ζ ∧ 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
    ∀ Z : Interaction d, ∀ H : Contacts Z U b, Regime Z U ε b C₀ ζ H →
    ∀ hu : 0 < U, ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop,
    ∀ [NeZero L], IsEvenTorusSize L → ∀ G : Layout d L, G.Canonical →
      G.Suitable U S ρ M k → G.Gain H ε c c₅ δ hu

theorem mixed_of_dense (h : DenseGain d) : Mixed d := by
  intro C₀ hC₀
  obtain ⟨C,bL,hC,hL,hline⟩ := corollary_6_2_proved d C₀ 1 hC₀ le_rfl
  obtain ⟨b₀,c,hb₀,hc,hgain⟩ := h C₀ hC₀
  obtain ⟨b₁,hb₁,hsmall⟩ := small_phase d hc hC
  refine ⟨min b₀ (min bL b₁),c,lt_min hb₀ (lt_min hL hb₁),hc,?_⟩
  intro b hb
  have hb' := hb.1
  have hbb := hb.2.trans (min_le_right _ _)
  have hlow := hsmall b ⟨hb.1,hbb.trans (min_le_right _ _)⟩
  obtain ⟨εL,hεL,hline'⟩ := hline b ⟨hb.1,hbb.trans (min_le_left _ _)⟩
  obtain ⟨M,hM,ρ,hρ,hm⟩ := hgain b ⟨hb.1,hb.2.trans (min_le_left _ _)⟩
  refine ⟨M,hM,ρ,hρ,?_⟩
  intro c₅ h₅
  filter_upwards [hm c₅ h₅,eventually_ge_atTop (10:ℝ)] with S hs hs'
  obtain ⟨ζ,εG,hζ,hεG,hG⟩ := hs
  obtain ⟨εP,hεP,hP⟩ := fee_small d M (S+1) C₀
    (show 0 < c * b ^ ((d.toReal-1)/d.toReal) by positivity)
  refine ⟨min ζ (1/(S+1)),min (min εG εL) (min εP (b/2)),
    lt_min hζ (by have : 0 < S := by linarith
                  positivity),lt_min (lt_min hεG hεL) (lt_min hεP (half_pos hb')),?_⟩
  filter_upwards [hG,hP,hline',budget d C₀,eventually_ge_atTop (128 * (548 * (d.toNat:ℝ))),
    eventually_ge_atTop (256*(1+padFactor d)),eventually_ge_atTop (256*(1+C)),
    (radii d).eventually_ge_atTop (2/b)] with U huG huP huL hbgt hpad hbound hsurf hrad
  intro ε he Z H hreg k δ hδ
  have hu : 0 < U := by linarith only [hreg.large]
  have he₁ := he.2.trans (min_le_left _ _)
  have he₂ := he.2.trans (min_le_right _ _)
  have hh := huG ε ⟨he.1,he₁.trans (min_le_left _ _)⟩ Z H
    (restrict_regime hreg (min_le_left _ _)) hu k (δ/2) (half_pos hδ)
  have hfee := huP.2 ε ⟨he.1,he₂.trans (min_le_left _ _)⟩
  have herr : ε + 1/polaronR d U ≤ b := by
    have ht : 1/polaronR d U ≤ b/2 := by
      rw [div_le_div_iff₀ (polaronR_pos d hu) (by norm_num)]
      linarith only [(div_le_iff₀ hb').mp hrad]
    linarith only [ht,he₂.trans (min_le_right _ _)]
  have hlin := all_sparse_lines (S := S+1) H hu (C := C) (δ := δ/2) (ε := ε)
    (fun q hq => huL ε ⟨he.1,he₁.trans (min_le_right _ _)⟩ Z hreg.bounds H q hq
      (δ/2) (half_pos hδ))
  filter_upwards [hh,hlin,hreg.bounds.2.2] with L hGain hLine hbounds
  intro inst heven G hcanon hg
  have hw := hg.2.2.1
  have hz := hs'.trans hw.1
  rw [← hg.1] at hfee
  have hp : G.Prepared H ε C₀ (min ζ (1/(S+1))) c C :=
    ⟨hreg,hbounds heven,(by decide : 3 ≤ 4).trans heven.1,hbgt,huP.1,hpad,hbound,hsurf,
      by rw [hg.1]; omega,hz,herr,G.prepare_gap hreg (min_le_right _ _) hu hw.2,
      G.prepare_fee hu hC₀ he.1 hb' hc hs' hw hfee,hlow⟩
  exact G.mixed_of_gain hp hC (hGain heven G hcanon hg) (hLine heven G ⟨hz,hw.2⟩)

theorem main_of_dense_gain (h : ∀ d : Dim, DenseGain d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_3 ∧ theorem_1_4 :=
  main_of_mixed fun d => mixed_of_dense (h d)

end ExactHubbard.Leaf
