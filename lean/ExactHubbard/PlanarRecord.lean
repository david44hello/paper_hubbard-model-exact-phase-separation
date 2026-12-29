-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarWeight
public import ExactHubbard.PlanarZone
public import ExactHubbard.PlanarConditions
public import ExactHubbard.PlanarLayer
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable [NeZero p] [NeZero p₁] {W : Window}

set_option maxHeartbeats 2500000 in
theorem planar_record
    (hU : 0 < U) (he : R = polaronR .d2 U) (hw : 0 < w) (h₂ : 0 < C₂)
    (hc : LayerConditions L p p₁ l l₁ G.q W R w m μ δ τ) (hq : 2 ≤ G.q)
    (hr : 10 ≤ r) (hM : r+10 ≤ G.M) (t : Draw .d2 G.q)
    (hP : (G.cleared s t hU f).RecordedBy P) (hg : IsLocalGauge (torusGraph 2 L) g) :
    let π := Exterior.law hq p l (G.dense s r)
    let B := G.lowSide s t
    let F := projectedFamily (numbered P) g
    let A := Heat.hotCore .d2 L G.q G.M R C₂ (G.phase s .full) F r
    let ψt := psiTildeHot G.q A
    π.mean (layerPrice p p₁ l l₁ W G.q R μ δ τ Bᶜ A F) +
      weightedKinetic .d2 R ψt F - m * weightedOccupation ψt F +
      ((1/441:ℝ)/4) * ∑ Q ∈ G.earning s r R C₂ F, familyExcess p₁ l₁ G.q W R F Q ≤
    π.mean (fun I => projectedEnergy P U (exchangeDensity 2) m (I ∪ B)ᶜ +
      (boundary .d2 L (I ∪ B)).card / R^2) +
    reductionCost δ ((G.q:ℝ)/R) * (∑ i, G.layerWeight s U (coord F i)) + 8*(L:ℝ)/R^2 := by
  intro π B F A ψt
  have hR : 0 < R := he.symm ▸ polaronR_pos .d2 hU
  have hL := hc.even.1
  have hl := hc.geometry.fine_small
  have hl' := hc.geometry.fine_large
  have hls := hc.bigSmall
  have hlg := hc.bigLarge
  have hloc := fun I (hi : 0 < π.weight I) => G.near_snapped hc.small hl hi
  have hz := G.cleared_empty hU s t f
  have hn : nsq F = 1 := projected_unit (d := .d2) (g := g) hg.sq_one (numbered P)
  let E := G.earning s r R C₂ F
  let S := G.collar s (G.M-1)
  let u := G.phase s .full
  have hshape : SurfaceLaw .d2 R w 10 G.q (G.dense s r) π :=
    Exterior.shape G.grid hc.small hl hc.geometry.surface u r
  have hsup := Heat.profile_hot (R := R) (M := G.M) (C₂ := C₂) (f := F) (r := r)
    (u := u) G.grid (by omega) (π := π) (fun I hi => (hloc I hi).1)
  have hsub : G.boundarySet s r ∪ Heat.hotZone .d2 L G.q G.M R C₂ u F r ⊆ S :=
    Finset.union_subset (G.surface_zone_near s hr hM) (G.hot_zone_near hU t hP hg hR h₂ hr hM)
  have hprof := Heat.support_split G.grid (by omega) hw hR hshape hc.stop G.M r C₂ u F
  have hsupport : HeatSupport π W G.q A (S.biUnion (cube G.q)) :=
    fun x hx => hprof x (fun hh => hx (Finset.biUnion_subset_biUnion_of_subset_left (cube G.q) hsub hh))
  have hb : π.mean (fun I => ∑ i, Flex.activeExterior .d2 R m Iᶜ Bᶜ (coord F i)) ≤
      π.mean (fun I => projectedEnergy P U (exchangeDensity 2) m (I ∪ B)ᶜ +
        (boundary .d2 L (I ∪ B)).card / R^2) := by
    refine π.mean_le fun I hi => ?_
    rw [he]
    exact projected_active hL hU hP hg (G.dense_gap (hloc I hi) hr t) hz m
  refine le_trans (register_layer (p := p) (p₁ := p₁) (l := l) (l₁ := l₁)
    W G.q R m μ δ τ π A B E hn (fun i => G.layerWeight s U (coord F i)) ?_)
    (add_le_add (add_le_add hb le_rfl) le_rfl)
  intro i
  have hn' := G.card_layerWeight hU s (coord F i)
  have hnone : occupation .d2 B (coord F i) = 0 :=
    (empty_internal (d := .d2) (B := B) (F := coord F i)
      (fun x hx => site_weight_zero hP hg (hz x hx) i)).2
  have he₁ := averaged_exchange hR hc.even G.grid hc.small hc.large
    (by omega) (by omega) (by omega) (by omega) hc.threshold.le hc.tolerance.1.le
    hc.thin hc.thin' B S π (G.collar_corners _ _)
    (fun I hi => G.dual_cover (hloc I hi) hr hM t)
    (fun I hi => ⟨fun x hx => G.collar_mono s (by omega : r+3 ≤ G.M-1)
      (G.two_rims hr t hw hR hshape hi x hx),
      fun z _ j => (G.two_planes t hshape hi z j).trans (by norm_num)⟩)
    (coord F i) hn'
  refine component_layer (by omega) hq G.grid hc.small hc.large W hc.alpha.ge
    (by rw [hc.alpha]; norm_num [alphaMin2D]) hR hc.width hc.tolerance.1 hc.tolerance.2
    hc.threshold hl (by omega) hc.stop hc.big hls hlg hc.slope hc.chemical hc.stop_price
    hc.truncation hc.loss hc.test hc.test' (G.dense s r) A B (S.biUnion (cube G.q)) E
    (coord F i) hnone ((mul_nonneg (Nat.cast_nonneg _) (nsq_nonneg _)).trans hn')
    (Finset.filter_subset _ _) hsup hsupport (fun z hz x hx => G.earning_kept hr hloc F hz hx)
    (G.union_layerWeight hU he (Finset.Subset.refl S) _)
    (G.support_layerWeight hU he hc.width hr hM t hloc hP hg i ?_)
    (G.union_layerWeight hU he (G.earning_near hM F) _) he₁
  intro x hx
  exact left_ne_zero_of_mul (Finset.mem_filter.mp hx).2

end ExactHubbard.Layout
