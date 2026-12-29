-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MaskReduction
public import ExactHubbard.WeightedRead
public import ExactHubbard.MixedScale
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open WeakExchange.Outside (siteCorner extProfile nonVoidZone extNonVoidCubes cubeWeight
  weightedKinetic weightedOccupation unifSiteLaw)
open Join Restore

set_option maxHeartbeats 2000000 in
theorem recorded_reduction :
    ∃ C_red : ℝ, 0 < C_red ∧
      ∀ (q l N_read : ℕ) [NeZero N_read] (W : Window)
        {J b R m μ δ δ' τ₀ A C_II C_φ C_ψ ξ : ℝ},
        1 / 2 ≤ W.α →
        2 ≤ N_read → 1 ≤ l → 2 * l ≤ q →
        (loopLen 3 (2 * l) : ℝ) ≤ (q : ℝ) →
        0 < J → R = polaronR .d3 (4 / J) → (W.s : ℝ) ≤ R →
        0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ₀ →
        Reading.readBondConst .d3 δ' τ₀ ≤ (1 + 1 / δ') * 32 * (N_read : ℝ) ^ 2 → 0 < ξ →
        0 ≤ A → 0 ≤ C_II → 0 ≤ C_φ → 0 ≤ C_ψ →
        |m - R ^ 2 * μ| ≤ δ' →
        (1 - δ / 2) * (1 + C_red * (1 + C_II) * δ' +
            (C_red / (δ' * τ₀)) * ((l : ℝ) / (W.s : ℝ)) ^ 2) +
          |R ^ 2 * μ| * (C_red / τ₀) * ((l : ℝ) / R) ^ 2 ≤ 1 - δ' →
        τ₀ + 1 / (N_read : ℝ) + 1 / (l : ℝ) + (l : ℝ) / (q : ℝ) +
          (1 + C_II) * δ' +
          ((1 + C_II) / δ') * (R ^ 2 * (N_read : ℝ) ^ 2 / (l : ℝ) ^ 6) +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀ * (N_read : ℝ))) * (R / (W.s : ℝ)) ^ 2 +
          (1 + |R ^ 2 * μ|) * (1 / (δ' * τ₀)) * (R / (W.s : ℝ)) ^ 2 *
            ((l : ℝ) ^ 4 * (1 + C_φ + C_ψ) ^ 2 / (q : ℝ) ^ 2) ≤ δ →
        ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Mesh] (D : Grid .d3 L q) {u : Sites .d3 L → Kind} (B : Region .d3 L),
        Bᶜ ⊆ nonVoidZone .d3 L q u →
          SpinLabelOneBodyFixedShift L l W R δ' C_II (loopLen 3 (2 * l) : ℝ) ((C_φ + C_ψ) / (q : ℝ)) →
          ∀ (π : Law (Region .d3 L))
            (ψ ψt : Sites .d3 L → ℝ) (hψ : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1),
          (∀ x, ψ x ^ 2 + ψt x ^ 2 = 1) →
          (∀ x, ψt x ≠ 0 → extProfile π x = 1) →
          ∀ (S₂ : Finset (Sites .d3 L)), S₂ ⊆ corners .d3 L q →
          (∀ I, 0 < π.weight I →
            (∀ x ∈ rim .d3 (I ∪ B) ∪ rim .d3 (I ∪ B)ᶜ, siteCorner q x ∈ S₂) ∧
            (∀ z ∈ S₂, ∀ j, ((planes .d3 (I ∪ B) (cube q z) j).card : ℝ) ≤ A)) →
          (∀ x, x ∉ S₂.biUnion (cube q) →
            (∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
              extProfile π y = extProfile π x ∧ ψ y = ψ x ∧ ψt y = ψt x) ∧
            (∀ a : Fin Dim.d3.toNat, ∀ t : ℕ, t < W.stop →
              extProfile π (x + (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x ∧
              extProfile π (x - (Pi.single a (t : ZMod L) : Sites .d3 L)) = extProfile π x)) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |extProfile π y - extProfile π x| ≤ C_φ / (q : ℝ)) →
          (∀ x ∈ S₂.biUnion (cube q),
            |∑ y ∈ Finset.univ.filter (fun y => (torusGraph Dim.d3.toNat L).Adj x y),
              (extProfile π y ^ 2 - extProfile π x ^ 2)| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ z : Sites .d3 L, ∀ a : Fin Dim.d3.toNat,
            |extProfile π (z + (Pi.single a 1 : Sites .d3 L)) ^ 2 +
              extProfile π (z - (Pi.single a 1 : Sites .d3 L)) ^ 2 -
              2 * extProfile π z ^ 2| ≤ C_φ / (q : ℝ) ^ 2) →
          (∀ x ∈ S₂.biUnion (cube q), ∀ y, (torusGraph Dim.d3.toNat L).Adj x y →
            |ψ y - ψ x| ≤ C_ψ / (q : ℝ) ∧ |ψt y - ψt x| ≤ C_ψ / (q : ℝ)) →
          ∀ {n : ℕ} {U : ℝ} {r : Recorded .d3 L n} {f : Ensemble .d3 L}
            {g : TJConf (V .d3 L) → ℝ},
          4 ≤ L → 0 < U → R = polaronR .d3 U → f.RecordedBy r →
          IsLocalGauge (torusGraph 3 L) g →
          (∀ I, 0 < π.weight I → Gap (d := .d3) I B) →
          (∀ x ∈ B, f.avg (emptyOp x) = 0) →
          let F := projectedFamily (numbered r) g
          (∀ η, F η ≠ 0 → ∀ a ∈ corners .d3 L q, D.fits J b (u a) a (holes η)) →
          π.mean (fun I =>
            mixedMean l τ₀ (unifSiteLaw .d3 L) Bᶜ (coord F) (fun v s ω =>
              reducedPrice W R μ δ Iᶜ ψ hψ (mixedPairObs l τ₀ Bᶜ (coord F) v s ω))) +
            weightedKinetic .d3 R ψt F - m * weightedOccupation ψt F -
            C_red * (1 + |R ^ 2 * μ|) * δ * ((q : ℝ) / R) ^ 3 *
              cubeWeight D J (normShadow F) (extNonVoidCubes .d3 L q π u) -
            C_red * (1 + C_φ + C_φ ^ 2 + C_ψ ^ 2 + A * ((l : ℝ) / R) * ((q : ℝ) / R)) *
              ((q : ℝ) / R) * cubeWeight D J (normShadow F) S₂ -
            ξ * vol .d3 R (Finset.univ : Region .d3 L) ≤
          π.mean (fun I => projectedEnergy r U (exchangeDensity 3) m (I ∪ B)ᶜ +
            (boundary .d3 L (I ∪ B)).card / R^3) := by
  obtain ⟨C,hC,hred⟩ := Flex.two_region_reduction
  refine ⟨C,hC,?_⟩
  intro q l N _ W J b R m μ δ δ' τ A CII Cφ Cψ ξ hα hN hl hlq hloop hJ hr hs
    hδ hδ1 he he1 hτ hbond hξ hA hII hφ hψ hsl hk hc
  filter_upwards [hred q l N W hα hN hl hlq hloop hJ hr hs hδ hδ1 he he1 hτ hbond
    hξ hA hII hφ hψ hsl hk hc] with L h
  intro inst mesh D u B hb htest π ψ ψt hψ' hpart hsupp S₂ hS₂ hsurf hloc hlip hlap hd2
    hψlip n U r f g hL hu hR hr' hg hgap hzero F hfits
  have hz (i) (x) (hx : Exclusion.siteWt (coord F i) x ≠ 0) : x ∈ Bᶜ :=
    Finset.mem_compl.mpr fun hmem => hx (site_weight_zero hr' hg (hzero x hmem) i)
  have hf (i) (η) (hη : coord F i η ≠ 0) : F η ≠ 0 := by
    intro heq
    apply hη
    simp [coord,heq]
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h D B hb htest π ψ ψt hψ' hpart hsupp S₂ hS₂ hsurf hloc hlip hlap hd2 hψlip
      (hz i) (fun η hη => hfits η (hf i η hη))
  have hn : nsq F = 1 := projected_unit (d := .d3) (g := g) hg.sq_one (numbered r)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    weight_kinetic,weight_occupation,sum_weight,sum_mass,hn,mul_one] at h₁
  have heq : π.mean (fun I =>
      mixedMean l τ (unifSiteLaw .d3 L) Bᶜ (coord F) (fun v s ω =>
        reducedPrice W R μ δ Iᶜ ψ hψ' (mixedPairObs l τ Bᶜ (coord F) v s ω))) =
      ∑ i, π.mean (fun I => Flex.labelMean .d3 L l τ (unifSiteLaw .d3 L) Bᶜ (coord F i)
        (scalarPrice l τ W R μ δ Bᶜ Iᶜ ψ hψ' (coord F i))) := by
    simp_rw [mixed_price_eq,Law.mean_sum]
  rw [heq]
  refine h₁.trans ?_
  rw [← Law.mean_sum]
  refine π.mean_le fun I hi => ?_
  rw [hR]
  exact projected_active hL hu hr' hg (hgap I hi) hzero m

end ExactHubbard.Coherent
