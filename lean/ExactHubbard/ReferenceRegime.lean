-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HighEnergy
public import ExactHubbard.PriceFloor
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

open Join Restore Leaf GluePrice
variable {d : Dim} {C₀ b σ δ M : ℝ}

/-- An approximate physical minimizer at the upper contact. Each number
record has a fixed hole sector, but the reference need not be pure after
the doublons are measured. -/
structure HighState {Z : Interaction d} {U b : ℝ} (H : Contacts Z U b)
    (C₀ ε σ δ M C ξ : ℝ) (L : ℕ) [NeZero L] where
  p : ℝ
  f : Ensemble d L
  n : ℕ
  r : Recorded d L n
  recorded : f.RecordedBy r
  allowed : AllowedAt Z L U C₀ (kappaConst d+1) ε H.m
  large : 300000 ≤ U
  bulk : |H.a₀ - exchangeDensity d.toNat| ≤ ε
  lowest : Lowest Z U H.a₀ H.m L p
  approx : |p-H.p| ≤ ξ
  ξsmall : ξ ∈ Set.Icc (0:ℝ) 1
  physical : f.energy Z U H.a₀ H.m Finset.univ 0 ≤ (-p+ξ)*volume d U L
  sea : seaBulkDefect d L (polaronR d U) (reducedSlope d U H.m C₀) + 2*ε + p ≤ M
  slope : |reducedSlope d U H.m C₀ - kappaConst d| ≤ σ
  nonneg : 0 ≤ reducedSlope d U H.m C₀
  lower : (1-9*b)*rhoStarConst d ≤ vacancyDensity U f
  upper : f.avg (localVacancies Finset.univ) ≤ rhoStarConst d * volume d U L
  load : ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
    Marginal.Reference.load (polaronR d U) Finset.univ g (numbered r) ≤
      C * vol d (polaronR d U) (Finset.univ : Region d L)
  energy : ∀ {g : TJConf (V d L) → ℝ}, IsLocalGauge (torusGraph d.toNat L) g →
    surfaceEnergy d (polaronR d U) (kappaConst d) Finset.univ
      (Marginal.amplitudes g (numbered r).ψ) ≤ δ * volume d U L

set_option maxHeartbeats 2200000 in
theorem high_states (d : Dim) (hc : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {b σ δ M : ℝ}, b ∈ Set.Ioc (0:ℝ) (1/16) →
    0 < σ → 0 < δ → 0 < M →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, 0 < U ∧ ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
      ∀ (Z : Interaction d), Z.Bounds U C₀ ε → ∀ H : Contacts Z U b,
      ∀ x : ℝ, 0 < x → ∃ ξ ∈ Set.Ioc (0:ℝ) x, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L],
      IsEvenTorusSize L → Nonempty (HighState H C₀ ε σ δ M C ξ L) := by
  obtain ⟨C,hC,hload⟩ := physical_load d C₀
  refine ⟨C,hC,?_⟩
  intro b σ δ M hb hσ hδ hM
  obtain ⟨R₀,s,_,hs,hsea⟩ := seaBulkDefect_eventually_le d (show 0 < M/4 by positivity)
  let a := min (min (min σ s) (kappaConst d)) (min δ (min M 1))
  have hk := Sec1.kappaConst_pos d
  have ha : 0 < a := lt_min (lt_min (lt_min hσ hs) hk) (lt_min hδ (lt_min hM one_pos))
  have hmin : ((a ≤ σ ∧ a ≤ s) ∧ a ≤ kappaConst d) ∧ a ≤ δ ∧ a ≤ M ∧ a ≤ 1 := by
    simpa only [le_min_iff] using (show a ≤ min (min (min σ s) (kappaConst d)) (min δ (min M 1)) from le_rfl)
  obtain ⟨⟨⟨haσ,has⟩,hak⟩,had,haM,ha1⟩ := hmin
  let t := a/16
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨e,he,hreg⟩ := regime d hc hb ht
  have hj : Tendsto exchangeJ atTop (𝓝 (0:ℝ)) :=
    (tendsto_nhdsWithin_iff.mp small_exchange).1
  have hρ := Sec1.rhoStarConst_pos d
  have hb' := hb.1
  refine ⟨min e t,lt_min he ht,?_⟩
  filter_upwards [hreg,Leaf.budget d C₀,hload,tolerances d C₀ ht,
    (Layout.radii d).eventually_ge_atTop R₀,eventually_ge_atTop (300000:ℝ),
    hj.eventually (ge_mem_nhds (by positivity : 0 < 4*b*rhoStarConst d))]
    with U hregU hB huLoad htol hR hu hj'
  have hp : 0 < U := by linarith only [hu]
  refine ⟨hp,?_⟩
  intro ε he' Z hz H x hx
  have hε := he'.2.trans (min_le_right _ _)
  have h := hregU ε ⟨he'.1,he'.2.trans (min_le_left _ _)⟩ Z hz H
  have hback := background hB hc.le hz H.limit.1
  have hm := abs_le.mp h.slope
  have hg := abs_le.mp htol.2
  have hμ : |reducedSlope d U H.m C₀ - kappaConst d| ≤ a := by
    unfold reducedSlope
    unfold t at hm hg
    rw [abs_le]; constructor <;> linarith only [hm.1,hm.2,hg.1,hg.2,ha]
  obtain ⟨N,_,hN⟩ := hsea _ _ hR (hμ.trans has)
  let ξ := min x t
  have hξ := lt_min hx ht
  have hξ' : ξ ≤ t := min_le_right _ _
  have hξ1 : ξ ≤ 1 := hξ'.trans (by unfold t; linarith)
  refine ⟨ξ,⟨hξ,min_le_left _ _⟩,?_⟩
  filter_upwards [high_contact hp hb H hξ,hz.2.2,eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (polaronR d U))]
    with L hchoice hZ hNL hrL
  intro inst htL
  obtain ⟨p,hl,hp',j,hj₀,hj₁,hj₂,ψ,hψ,hn,hf⟩ := hchoice htL
  let f := Pure (d := d) ψ hn
  obtain ⟨n,r,hr⟩ := recorded_exists f
  have hA : AllowedAt Z L U C₀ (kappaConst d+1) ε H.m :=
    ⟨hZ htL,h.large,h.cost,h.radius,h.positive,h.small,
      ⟨by unfold t at hm; linarith only [hak,hm.1,hk],h.right⟩,by have := htL.1; omega⟩
  have hpp := abs_le.mp hp'
  have hdens := reference_interval hA hl hξ1 (by linarith only [hj']) hj₀ hj₁ hj₂ hψ hn hf
  have hp₀ : -1 ≤ p := by linarith only [hpp.1,h.pressure.1,hξ1]
  refine ⟨⟨p,f,n,r,hr,hA,hu,hback,hl,hp',⟨hξ.le,hξ1⟩,hf,?_,hμ.trans haσ,?_,
    hdens.1,hdens.2,fun hg' => huLoad hA htL hrL hback hl hp₀ hξ1 hr hg' hf,?_⟩⟩
  · have hs' := hN L hNL
    have hpr := h.pressure.2
    unfold t at hpr hε hξ'
    linarith only [haM,hε,hpr,hξ',hpp.2,hs',hM]
  · linarith only [hak,(abs_le.mp hμ).1]
  intro g hg'
  refine reference_energy hA htL hback hr hg' hl hξ1 hf hdens.2 hδ ?_ ?_
  · unfold raisedSlope
    unfold t at hm hg
    rw [abs_le]; constructor <;> linarith only [hm.1,hm.2,hg.1,hg.2,had,hδ]
  have hh := htol.1
  unfold t at hξ' hε hh
  linarith only [had,hξ',hε,hh,hpp.1,h.pressure.1,hδ]

end ExactHubbard.Coherent
