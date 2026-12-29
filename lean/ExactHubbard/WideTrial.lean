-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ClipCompare
public import SquareTJ.WideHotWave2D
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.JointState
open scoped Matrix ComplexConjugate

open MeasureTheory Join Leaf Restore Reading
open scoped ComplexOrder
open SquareTJ.WideJoin2D SquareTJ.WideCells2D
variable {L : ℕ} [NeZero L] {A B : Region .d2 L}
    {τ R w ς ζ : ℝ} {kc : ℕ} {P P' : Finset (Region .d2 L)}
    {ι ι' κ κ' K H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    [Fintype κ] [Fintype κ'] [Fintype H]
    {s : Side A τ P ι κ} {r : Side B τ P' ι' κ'} (G : WideGluing R w ς ζ kc s r K H)
    {U a₀ μ p C₀ ε D : ℝ} {Z : Interaction .d2} {f f' : Ensemble .d2 L}
    {col : V .d2 L → Bool}

set_option maxHeartbeats 2200000 in
/-- Electronic joining when the retained amplitude is also cut off near hot cubes. -/
theorem wide_clipped_trial (S₀ : Region .d2 L) (h : AllowedAt Z L U C₀ D ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity 2| ≤ ε)
    (k : V .d2 L → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) (U/4))
    (hc : ∀ x y, (torusGraph 2 L).Adj x y → col x ≠ col y)
    (hL : 4 ≤ L) (i₀ : H) (hf : Realizes f (JointHotCut.removed s R S₀ 0) col 1)
    (hf' : Realizes f' r col (prefixSign (d := .d2) A))
    {α : Type} [Fintype α] {Ξ : TJConf (V .d2 L) → EuclideanSpace ℂ α}
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (SquareTJ.Wide.Hot.trial G S₀ 0) Ξ) :
    margin (d := .d2) U p C₀ ε k A B ≤
      f.energy Z U a₀ μ A k + chargeEdge U f A +
      (f'.energy Z U a₀ μ B 0 + chargeEdge U f' B) +
        increment .d2 A B (polaronR .d2 U) (reducedSlope .d2 U μ C₀) Ξ := by
  obtain ⟨β,hβ,u,hu,hi,hx⟩ := hf
  obtain ⟨δ,hδ,v,hv,hj,hy⟩ := hf'
  have := readMeasure_sigma A τ P ι
  have := readMeasure_sigma B τ P' ι'
  let M := polaronR .d2 U
  let m := reducedSlope .d2 U μ C₀
  have hh (ω : ReadPair A B τ P P' ι ι') :=
    choose_sea G.hd col (split (d := .d2) A (u ω.1)) (split (d := .d2) B (v ω.2))
      (sideWideT_contraction s (X := layer A B) Finset.inter_subset_left ς ζ R G.divides ω.1)
      (sideWideT_contraction r (X := layer A B) Finset.inter_subset_right ς ζ R G.divides ω.2)
      (fun z _ => SquareTJ.Wide.Hot.budget G S₀ ω z) (G.positive ω) (G.bounded ω)
      (G.subset ω) (SquareTJ.Wide.Hot.vanish G S₀ ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx) (hx ω.1) (hy ω.2) M m
  choose S hS using hh
  obtain ⟨hint,he⟩ := increment_integral hr A B M m
  dsimp only [M,m] at he
  rw [he]
  exact surface_trial h hl ha ⟨G.hd,G.separated⟩ k hk hu hv.sectors hi
    (fun y => split_carried (hj y))
    (W := fun ω => layerDefectIso
      (sideWideT_contraction s (X := layer A B) Finset.inter_subset_left ς ζ R G.divides ω.1)
      (sideWideT_contraction r (X := layer A B) Finset.inter_subset_right ς ζ R G.divides ω.2)
      _ _ _ (fun z _ => SquareTJ.Wide.Hot.budget G S₀ ω z))
    (w := fun ω => seaDet (seaInput (G.positive ω) (G.bounded ω)) (S ω))
    (fun _ => layerDefectIso_isometry _ _ _ _ _ _)
    (fun ω => (sea_spec _).2.2.2.1 (S ω))
    (fun ω => assigned G.hd col (G.subset ω) (G.state ω) (G.spin ω) i₀ (G.unit ω)
      (fun x hx _ => G.norm ω x hx))
    (fun _ => assigned_support _ _ _ _ _ _ _ _)
    (whole_local G.hd hc) hL hint (ae_of_all _ hS)


open JointHotCut HotCubes
variable {g : TJConf (V .d2 L) → ℝ}

set_option maxHeartbeats 1600000 in
/-- Exchange a bound for the modified projected wave for a bound on the
unmodified physical inputs, with a fee for the affected region only. -/
theorem wide_clip_compare (h : AllowedAt Z L U C₀ D ε μ) (hl : Lowest Z U a₀ μ L p)
    (ha : |a₀ - exchangeDensity 2| ≤ ε)
    (hu : 300000 ≤ U) (hL : 4 ≤ L)
    (k : V .d2 L → ℝ) (hk : ∀ x, k x ∈ Set.Icc (0:ℝ) (U/4))
    (hbip : Bipartite (torusGraph 2 L))
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (hf : Records g f s.wave) (hf' : Records g f' r.wave)
    (hR : R = polaronR .d2 U) (hτ : 0 < τ)
    (i₀ : H) (S : Region .d2 L) (Ξ : Output .d2 L)
    (hr : Resolves (Gluing.productMeasure A B τ P P' ι ι') (SquareTJ.Wide.Hot.trial G S 0) Ξ)
    (hi : SameReducedState A Ξ (removed s R S 0).wave)
    (hj : SameReducedState B Ξ r.wave)
    (E : ℝ) :
    let m := reducedSlope .d2 U μ C₀
    surfaceEnergy .d2 R m Finset.univ Ξ ≤ surfaceEnergy .d2 R m A s.wave +
      surfaceEnergy .d2 R m B r.wave + E →
    margin (d := .d2) U p C₀ ε k A B ≤
      f.energy Z U a₀ μ A k + chargeEdge U f A +
      (f'.energy Z U a₀ μ B 0 + chargeEdge U f' B) +
        (E + clipCost .d2 C₀ ε * regionVol (d := .d2) U (lostSites .d2 R S A)) := by
  intro m he
  have h₁ := clip_energy h hu hL hg hbip hf S A k (fun x => (hk x).2) a₀
  have h₂ := clip_edge R S A f U
  have h₃ := clip_records (s := s) R S (by omega) hg hbip hf
  obtain ⟨col,hc⟩ := hbip
  have h₄ := wide_clipped_trial G S h hl ha k hk hc hL i₀
    (realized hc (one_mul 1) (by omega) hg hτ h₃)
    (realized hc (prefix_sq A) (by omega) hg hτ hf') hr
  rw [increment,← hR,hi.surfaceEnergy_eq _ _ (Finset.Subset.refl A),
    hj.surfaceEnergy_eq _ _ (Finset.Subset.refl B)] at h₄
  dsimp only at h₁
  rw [← hR] at h₁
  change _ - surfaceEnergy .d2 R m A (removed s R S 0).wave ≤ _ at h₁
  unfold m at *
  linarith only [h₁,h₂,h₄,he]

end ExactHubbard.Coherent
