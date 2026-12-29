-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.GainRates
public import ExactHubbard.PhysicalGain
public import ExactHubbard.InterfacePrice
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb CellSurface FixedU.Marginal
open Outside (lossCoeff)

def meshLeading (B B' C₀ C₂ C ς C₁ : ℝ) :=
  C₁*(1+B) + (leadingEdge C₀ C₂ ς*(1+B') + referenceEdge C ς)

def meshTail (H H' C₀ C₂ ς ζ w η C₁ Cw : ℝ) :=
  (C₁*H*3^Dim.d3.toNat+Cw) + (leadingEdge C₀ C₂ ς*H'*3^Dim.d3.toNat + sideCharge C₀ w ς ζ η)

lemma add_prices {x a b c d d' e f i j : ℝ}
    (h : a+b ≤ c+d+i+e+f) (hi : x ≤ j) (hj : i+j ≤ d') :
    a+b+x ≤ c+d+d'+e+f := by
  linarith only [h,hi,hj]

set_option maxHeartbeats 2000000 in
theorem mesh_gain :
    ∃ B H B' H' C C₃ C₄ R₀ : ℝ,
    0 < B ∧ 0 < H ∧ 0 < B' ∧ 0 < H' ∧ 0 < C ∧ 0 < C₃ ∧ 0 < C₄ ∧ 1 ≤ R₀ ∧
    ∀ {L p N : ℕ} [NeZero L] [NeZero N] (G : Layout .d3 L) (W : Window)
      {U b c₅ cT cp c₀ w ς ζ η C₀ C₂ C₁ Cw Cref τ μ ε δ δ₁ δ₂ ξ ξ₀ k : ℝ},
    let R := polaronR .d3 U
    let l := Exterior.side R
    let s₁ := (G.q:ℝ)/R
    ∀ (hu : 0 < U) (hτ : 0 < τ) (hq : 2 ≤ G.q) (hp : CellParams L p l)
      (K : Cells .d3 L R w),
    R₀ ≤ R → 20*(2*l+2) ≤ L → 1 ≤ w → 42*w*R ≤ (G.q:ℝ) →
    Exterior.Geometry R w G.q l N → b ∈ Set.Ioc (0:ℝ) (1/8) →
    0 < η → 2*η ≤ b → 0 ≤ C₁ → 1 ≤ C₂ → 0 ≤ Cw → 0 < cT → 0 < cp → 0 < c₀ →
    0 ≤ ε → 0 ≤ δ → δ ≤ 1/2 → (1-δ)*ε ≤ δ/4 → 0 ≤ ξ → 0 ≤ ξ₀ →
    0 ≤ δ₁ → δ₁ ≤ b → 0 ≤ δ₂ →
    G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂ →
    meshLeading B B' C₀ C₂ Cref ς C₁ * (1/w+b) ≤ priceTarget .d3 b (gainConstant cT cp) →
    meshTail H H' C₀ C₂ ς ζ w η C₁ Cw ≤ k →
    lossCoeff .d3 C₃ C₄ (C₂+1) R τ l N ≤ rhoStarConst .d3 * δ₁ →
    Exterior.factor w η * (lossCoeff .d3 C₃ C₄ (C₂+1) R τ l N * s₁^3) ≤ δ₂ →
    (∀ O, IsGridUnion (cornerTorusGrid .d3 L G.q) O →
      let π := Exterior.law hq p l O
      SurfaceLaw .d3 R w 10 G.q O π → ∀ p, WeakExchange.Pair.Replacement
        W K μ η C₁ C₂ Cw ε ξ G.q O π.complRegion p) →
    (∃ A, CubeBudget G.grid W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ₀ A) →
    G.MeshGain W Cref C₀ C₂ U b (gainConstant cT cp) c₅ w ς ζ η μ δ (ξ₀+ξ) k
      (earningRate cT c₀) hu hτ hq hp K := by
  obtain ⟨B,H,hB,hH,hcollar⟩ := collar_trial
  obtain ⟨B',H',hB',hH',hfirst⟩ := interface_price
  obtain ⟨C,R₁,hC,hR₁,hocc⟩ := Heat.occupation_enlarged_eps .d3 zero_lt_one
  obtain ⟨C₃,C₄,R₂,hC₃,hC₄,hR₂,hloss⟩ := spin_bounds
  refine ⟨B,H,B',H',C,C₃,C₄,max R₁ R₂,hB,hH,hB',hH',hC,hC₃,hC₄,
    hR₁.trans (le_max_left _ _),?_⟩
  intro L p N inst instN G W U b c₅ cT cp c₀ w ς ζ η C₀ C₂ C₁ Cw Cref τ μ ε δ δ₁ δ₂ ξ ξ₀ k
    R l s₁ hu hτ hq hp K hbig hL hw h42 hgeo hb hη hηb h₁ h₂ hwc hcT hcp hc₀
    hε hd hd' he hξ hξ₀ hd₁ hd₁' hd₂ hrates hlead htail hl₁ hl₂ hrep hbudget
  have hr₁ := (le_max_left _ _).trans hbig
  have hr₂ := (le_max_right _ _).trans hbig
  have hR := hR₁.trans hr₁
  have hr := zero_lt_one.trans_le hR
  have hw' := zero_lt_one.trans_le hw
  have hv : 42*w ≤ s₁ := (le_div_iff₀ hr).mpr h42
  have hwidth : 10 ≤ s₁ := by linarith only [hv,hw]
  have hw3 : w ≤ 3*s₁ := by linarith only [hv,hw]
  have hbuf := buffer_fits hR hwidth
  have h4 : 4*R ≤ (G.q:ℝ) := by linarith only [h42,le_mul_of_one_le_left hr.le hw,hr]
  have h21 : 21*w*R ≤ (G.q:ℝ) := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hgeo.loop
  obtain ⟨A,hA⟩ := hbudget
  intro s hs _ ψ ho hn t n P g hP hg
  let Z := (G.lowSide s t)ᶜ
  let F := projectedFamily (numbered P) g
  have hF : nsq F = 1 := projected_unit (d := .d3) (g := g) hg.sq_one _
  let v := validCellParams_iff_cellParams.mpr hp
  let β := recordBeta v hτ G.q K η F
  have hβ := recordBeta_nonneg v hτ G.q K η F
  obtain ⟨T,hT⟩ := spin_realization G hp hτ hr Z F hF K W μ δ η
  have htrace := hloss G t hp F hgeo.read hgeo.pos hL hτ hr₂ (by linarith only [hwidth] : 1 ≤ s₁)
    hgeo.loop hF hw hη hl₁ hl₂ hT
  let z := G.profile K W η C₂ F β T Z
  have hz (a) : z a ∈ Set.Icc (0:ℝ) (2*s₁^3) := G.profile_bounds hr hβ a
  have hocc' (a) (ha : a ∈ corners .d3 L G.q) :
      occupation .d3 (enlarged .d3 L G.q a) F ≤
        Heat.fiveEnergy .d3 R G.q F a + C * G.scale U 0^3 := by
    have h := hocc (by omega : 3 ≤ L) G.grid hr₁ (by linarith only [hwidth] : 1 ≤ s₁) ha F
    rw [hF,mul_one,one_mul] at h
    rw [G.scale_base]
    exact h
  refine ⟨z,fun a => (hz a).1,fun a _ => by rw [G.scale_base]; exact (hz a).2,?_⟩
  intro r h10 hM
  let O := G.dense s r
  let π := Exterior.law hq p l O
  have hπ : SurfaceLaw .d3 R w 10 G.q O π := Exterior.shape G.grid hp hgeo.fine hgeo.surface
    (G.phase s .full) r
  have hf := G.boundary_full hu hbuf hb.1 hs ho hn t hP hg (T := T) hT.positions h10 hM
  have hgrid : IsGridUnion (cornerTorusGrid .d3 L G.q) O :=
    cornerTorusGrid_isGridUnion .d3 G.grid.divides
      (show G.core s .full r ⊆ corners .d3 L G.q from Finset.filter_subset _ _)
  have htrial := hcollar G F t π hr hw h42 hb.1.le hη.le (by linarith only [hηb,hη]) hd₁'
    h₁ hwc hε h10 hM hβ hf htrace (fun i => hrep O hgrid hπ _)
  have hcost := hfirst (C := Cref) (C₀ := C₀) (C₂ := C₂) (ς := ς) (ζ := ζ)
    G hp hτ hT hf hr hw hw3 hb.1.le hη hηb
  have hfee := G.collar_nonnegative hw' hb.1 hr (mul_nonneg h₁ (by positivity : 0 ≤ 1+B))
    (by positivity : 0 ≤ C₁*H*3^Dim.d3.toNat + Cw) (fun a => (hz a).1) (G.boundarySet s r)
  have hprice := G.physical_gain hu hb hbuf h₂ hC.le hw' h4 h21 h10 hM hp hτ
    (π := π) (fun _ hi => G.near_snapped hp hgeo.fine hi) hcT hcp hc₀ hd hd' he
    hξ hξ₀ hfee hd₁ hd₂ hrates hs ho hn t hP hg hA hT hβ htrace hocc' htrial
  unfold meshLeading at hlead
  unfold meshTail at htail
  exact add_prices hprice hcost (cost_pair (r := r) G s hu z (fun a => (hz a).1) hlead htail)

end ExactHubbard.Layout
