-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.HeatShape
public import ExactHubbard.HeatCollar
public import ExactHubbard.HeatPower
public import ExactHubbard.RecordedReduction
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface
open HubbardCoexistence.Phys.Plaquette
open Exterior (smallCosts smallKinetic)
open WeakExchange.Outside (extProfile nonVoidZone extNonVoidCubes cubeWeight
  weightedKinetic weightedOccupation unifSiteLaw siteCorner)
variable {L n l p r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d3 L) → ℝ}
    {ψ : Vec .d3 L} {P : Recorded .d3 L n} {f : Ensemble .d3 L}

def DualSurface (s : G.Record) (_r : ℕ) (B : Region .d3 L) (π : Law (Region .d3 L)) : Prop :=
  ∀ I, 0 < π.weight I →
    (∀ x ∈ rim .d3 (I ∪ B) ∪ rim .d3 (I ∪ B)ᶜ, siteCorner G.q x ∈ G.collar s (G.M-1)) ∧
    (∀ z ∈ G.collar s (G.M-1), ∀ j, ((planes .d3 (I ∪ B) (cube G.q z) j).card : ℝ) ≤ 12)

def contourPrice (C R μ δ : ℝ) (q l : ℕ) : ℝ :=
  C * (1 + |R^2 * μ|) * δ * ((q:ℝ)/R)^3 +
  C * (1 + 1800 + 1800^2 + 4^2 + 12 * ((l:ℝ)/R)*((q:ℝ)/R)) * ((q:ℝ)/R)

def contourCost (s : G.Record) (U : ℝ) (ψ : Vec .d3 L) (hn : ‖ψ‖ = 1) :=
  activeFactor .d3 G.M * G.payment U s ψ +
    (Pure (d := .d3) ψ hn).avg (localDoublons (G.nearSites s)) /
      (rhoStarConst .d3 * G.scale U 0 ^ Dim.d3.toNat)

def layerBill [Flex.Mesh] {ι : Type} [Fintype ι] (W : Window) (l : ℕ) (R μ δ τ : ℝ)
    (B : Region .d3 L) (F : Heat.Family ι .d3 L) (A : Region .d3 L)
    (I : Region .d3 L) :=
  mixedMean l τ (unifSiteLaw .d3 L) Bᶜ (coord F) (fun v z ω =>
    reducedPrice W R μ δ Iᶜ (psiHot G.q A) (psiHot_mem_Icc G.q A)
      (mixedPairObs l τ Bᶜ (coord F) v z ω))

lemma join_charges {a b c d e y z : ℝ} (h : a-b-c-d ≤ e) (hy : b ≤ y) (hz : c ≤ z) :
    a ≤ e+(y+z)+d := by
  linarith only [h,hy,hz]

set_option maxHeartbeats 2600000 in
theorem cubic_layer :
    ∃ C : ℝ, 0 < C ∧ ∀ {q l N : ℕ} [NeZero N] (W : Window)
      {U b R m μ δ δ' τ CII ξ : ℝ},
      1/2 ≤ W.α → 2 ≤ N → 1 ≤ l → 8*l ≤ q →
      (loopLen 3 (2*l) : ℝ) ≤ q → W.stop ≤ q →
      ∀ hu : 0 < U, 0 < b → b ≤ 1/8 → R = polaronR .d3 U → (W.s : ℝ) ≤ R →
      0 < δ → δ ≤ 1 → 0 < δ' → δ' ≤ 1 → 0 < τ →
      Reading.readBondConst .d3 δ' τ ≤ (1 + 1 / δ') * 32 * (N:ℝ)^2 → 0 < ξ →
      0 ≤ CII → |m - R^2*μ| ≤ δ' →
      smallKinetic C CII δ δ' τ R μ l W → smallCosts CII δ δ' τ R μ q l N W →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [Flex.Mesh] (G : Layout .d3 L),
        G.q = q → Flex.fixed L q l W R δ' CII →
        ∀ {p n r : ℕ} {w C₂ c₅ : ℝ} {s : G.Record} {ψ : Vec .d3 L}
          {P : Recorded .d3 L n} {g : TJConf (V .d3 L) → ℝ},
        CellParams L p l → 0 < w → 10*w*R + 6*(l:ℝ) ≤ G.q → 0 < C₂ →
        ∀ (hq : 2 ≤ G.q), 10 ≤ r → r+10 ≤ G.M → s ∈ G.leaves →
        G.onLeaf U b c₅ s ψ → ∀ hn : ‖ψ‖ = 1, ∀ t : Draw .d3 G.q,
        (G.cleared s t hu (Pure (d := .d3) ψ hn)).RecordedBy P →
        IsLocalGauge (torusGraph 3 L) g →
        let π := Exterior.law hq p l (G.dense s r)
        let B := G.lowSide s t
        G.DualSurface s r B π →
        let F := projectedFamily (numbered P) g
        let A := Heat.hotCore .d3 L G.q G.M R C₂ (G.phase s .full) F r
        let ψt := psiTildeHot G.q A
        π.mean (G.layerBill W l R μ δ τ B F A) +
          weightedKinetic .d3 R ψt F - m * weightedOccupation ψt F ≤
        π.mean (fun I => projectedEnergy P U (exchangeDensity 3) m (I ∪ B)ᶜ +
          (boundary .d3 L (I ∪ B)).card / R^3) +
        contourPrice C R μ δ G.q l * G.contourCost s U ψ hn + ξ * volume .d3 U L := by
  obtain ⟨C,hC,hred⟩ := recorded_reduction
  refine ⟨C,hC,?_⟩
  intro q l N _ W U b R m μ δ δ' τ CII ξ hα hN hl hlq hloop hst hU hb hb' hRJ hsR hδ hδ1
    hd hd1 ht hbond hξ hII hsl hkin hcost
  have hR : 0 < R := hRJ.symm ▸ polaronR_pos .d3 hU
  have he : R = polaronR .d3 (4/exchangeJ U) := by rw [hRJ,exchangeJ,div_div_eq_mul_div]; congr 1; ring
  have ha := hred q l N W (b := b) (A := 12) (C_φ := 1800) (C_ψ := 4)
    hα hN hl (by omega) hloop (by unfold exchangeJ; positivity) he hsR hδ hδ1 hd hd1 ht hbond hξ
    (by norm_num) hII (by norm_num) (by norm_num) hsl hkin hcost
  filter_upwards [ha,eventually_ge_atTop 4] with L hL h4
  intro inst mesh G hq' hfix p n r w C₂ c₅ s ψ P g hp hw hcoll h₂ hq hr hrM hleaf ho hn t
    hP hg π B hsurf F A ψt
  subst q
  let O := G.dense s r
  let u := G.phase s .full
  have hshape : SurfaceLaw .d3 R w 10 G.q O π := Exterior.shape G.grid hp hlq hcoll u r
  have hloc := fun I (hi : 0 < π.weight I) => G.near_snapped hp hlq hi
  have hsup := Heat.profile_hot (R := R) (M := G.M) (C₂ := C₂) (f := F) (r := r)
    (u := u) G.grid (by omega) (π := π) (fun I hi => (hloc I hi).1)
  have hsub : G.boundarySet s r ∪ Heat.hotZone .d3 L G.q G.M R C₂ u F r ⊆ G.collar s (G.M-1) :=
    Finset.union_subset (G.surface_zone_near s hr hrM) (G.hot_zone_near hU t hP hg hR h₂ hr hrM)
  obtain ⟨_,hlip,haxis,hlap⟩ := Quartic.section8_profile (by omega : 3 ≤ L) hq p l O
  have hprofile := Heat.support_split G.grid (by omega) hw hR hshape hst G.M r C₂ u F
  have hz := G.cleared_empty hU s t (Pure (d := .d3) ψ hn)
  have hx := hL G.grid (u := G.activeKinds B) B (G.covers_active B) hfix π
    (psiHot G.q A) ψt (psiHot_mem_Icc G.q A) (psiHot_sq_add_psiTildeHot_sq G.q A) hsup
    (G.collar s (G.M-1)) (G.collar_corners _ _) hsurf
    (fun x hx => hprofile x (fun hh => hx (Finset.biUnion_subset_biUnion_of_subset_left (cube G.q) hsub hh)))
    (fun x _ y h => (hlip x y h).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun x _ => (hlap x).trans (div_le_div_of_nonneg_right (by norm_num [Dim.toNat]) (by positivity)))
    (fun z a => (haxis z a).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
    (fun _ _ _ h => psiHot_lipschitz G.grid.positive A h.symm)
    h4 hU hRJ hP hg (fun I hi => G.dense_gap (hloc I hi) hr t) hz (G.active_fits hP hg hz hb)
  have h₁ := G.active_weight hU ⟨hb,hb'⟩ hleaf ho hn t (G.region_collar hr t hloc)
    (by omega) hP hg
  have h₂' := G.active_weight hU ⟨hb,hb'⟩ hleaf ho hn t
    (Finset.Subset.refl (G.collar s (G.M-1))) (by omega) hP hg
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ C*(1+|R^2*μ|)*δ*((G.q:ℝ)/R)^3)
  have h₄ := mul_le_mul_of_nonneg_left h₂'
    (by positivity : 0 ≤ C*(1+1800+1800^2+4^2+12*((l:ℝ)/R)*((G.q:ℝ)/R))*((G.q:ℝ)/R))
  have hv : vol .d3 R (Finset.univ : Region .d3 L) = volume .d3 U L := by
    rw [hRJ,GlueAverage.vol_univ]; rfl
  rw [hv] at hx
  rw [contourPrice,add_mul _ _ (G.contourCost s U ψ hn)]
  exact join_charges hx h₃ h₄

end ExactHubbard.Layout
