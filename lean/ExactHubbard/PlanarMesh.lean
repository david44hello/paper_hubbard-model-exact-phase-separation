-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarRadius
public import ExactHubbard.MeshTheorem
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Coherent Leaf Absorb CellSurface FixedU.Marginal Coherent.PlanarCost

def planarLeading (B B' C₁ A : ℝ) :=
  C₁*(1+B) + 2*A*(1+B')

def planarTail (H H' C₁ Cw A M : ℝ) :=
  (C₁*H*3^Dim.d2.toNat+Cw) + (2*A*H'*3^Dim.d2.toNat+2*M)

set_option maxHeartbeats 2700000 in
theorem planar_mesh :
    ∃ B H B' H' C R₀ : ℝ,
    0 < B ∧ 0 < H ∧ 0 < B' ∧ 0 < H' ∧ 0 < C ∧ 1 ≤ R₀ ∧
    ∀ {L p p₁ l l₁ : ℕ} [NeZero L] [NeZero p] [NeZero p₁] (G : Layout .d2 L) (W : Window)
      {U b c₅ cT cp c₀ w η C₂ C₁ Cw A M τ μ ε δ δ₁ δ₂ ξ ξ₀ k m : ℝ},
    let R := polaronR .d2 U
    let s₁ := (G.q:ℝ)/R
    ∀ (hu : 0 < U) (hq : 2 ≤ G.q) (K : Cells .d2 L R w),
    LayerConditions L p p₁ l l₁ G.q W R w m μ δ τ → R₀ ≤ R → 1 ≤ w → 1000*w ≤ s₁ →
    (l:ℝ) ≤ R → (l₁:ℝ) ≤ R → b ∈ Set.Ioc (0:ℝ) (1/8) →
    0 < η → 2*η ≤ b → 0 ≤ C₁ → 1 ≤ C₂ → 0 ≤ Cw → 1 ≤ A → 0 ≤ M → 0 < cT → 0 < cp → 0 < c₀ →
    0 ≤ ε → (1-δ)*ε ≤ δ/4 → 0 ≤ ξ → 0 ≤ ξ₀ →
    0 ≤ δ₁ → δ₁ ≤ b → 0 ≤ δ₂ →
    G.PlanarGainRates U b C₂ C cp cT c₀ δ₁ δ₂ →
    planarLeading B B' C₁ A * (1/w+b) ≤ priceTarget .d2 b (gainConstant cT cp) →
    planarTail H H' C₁ Cw A M ≤ k →
    traceRate l l₁ R τ (C₂+1) ≤ rhoStarConst .d2 * δ₁ →
    PlanarCost.lossCoeff w η * (traceRate l l₁ R τ (C₂+1) * s₁^2) ≤ δ₂ →
    (∀ O, IsGridUnion (cornerTorusGrid .d2 L G.q) O →
      let π := Exterior.law hq p l O
      SurfaceLaw .d2 R w 10 G.q O π → ∀ p, WeakExchange.Pair.Replacement
        W K μ η C₁ C₂ Cw ε ξ G.q O π.complRegion p) →
    (∃ Q, CubeBudget G.grid W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ₀ Q) →
    G.PlanarMesh W A M C₂ U b (gainConstant cT cp) c₅ η μ δ τ (ξ₀+ξ) k
      (earningRate cT c₀) hu hq p p₁ l l₁ K := by
  obtain ⟨B,H,hB,hH,hcollar⟩ := planar_collar_trial
  obtain ⟨B',H',hB',hH',hfirst⟩ := planar_interface
  obtain ⟨C,R₀,hC,hR₀,hocc⟩ := Heat.occupation_enlarged_eps .d2 zero_lt_one
  refine ⟨B,H,B',H',C,R₀,hB,hH,hB',hH',hC,hR₀,?_⟩
  intro L p p₁ l l₁ inst ip ip₁ G W U b c₅ cT cp c₀ w η C₂ C₁ Cw A M τ μ ε δ δ₁ δ₂ ξ ξ₀ k m
    R s₁ hu hq K hc hbig hw h1000 hl hl₁ hb hη hηb h₁ h₂ hwc hA hM hcT hcp hc₀
    hε he hξ hξ₀ hd₁ hd₁' hd₂ hrates hlead htail hloss hloss' hrep hbudget
  have hR := hR₀.trans hbig
  have hr := zero_lt_one.trans_le hR
  have hw' := zero_lt_one.trans_le hw
  have h42 : 42*w*R ≤ (G.q:ℝ) := (le_div_iff₀ hr).mp (by linarith only [h1000,hw])
  have hwidth : 10 ≤ s₁ := by linarith only [h1000,hw]
  have hw3 : w ≤ 3*s₁ := by linarith only [h1000,hw]
  have hbuf := buffer_fits hR hwidth
  have h4 : 4*R ≤ (G.q:ℝ) := by linarith only [h42,le_mul_of_one_le_left hr.le hw,hr]
  have h21 : 21*w*R ≤ (G.q:ℝ) := by linarith only [h42,mul_pos hw' hr]
  obtain ⟨Q,hQ⟩ := hbudget
  intro s hs _ ψ ho hn t n P g hP hg
  let Z := (G.lowSide s t)ᶜ
  let F := projectedFamily (numbered P) g
  have hF : nsq F = 1 := projected_unit (d := .d2) (g := g) hg.sq_one _
  obtain ⟨T,hT⟩ := spin_sample p p₁ l l₁ G.q hF Z K W μ δ τ η
  let β := planeBeta T K η G.q
  have hβ := planeBeta_nonneg T K η G.q
  let e := familyExcess p₁ l₁ G.q W R F
  have hep := familyExcess_nonneg p₁ l₁ G.q W R F
  have htrace := G.planar_trace t hc hR hw hη h1000 hl hl₁ hloss hloss' hT
  let z := G.planeProfile K W η C₂ F (β+e) T Z
  have hz (a) : z a ∈ Set.Icc (0:ℝ) (2*s₁^2) :=
    G.planar_profile_bounds hr (β := β+e) (fun y => add_nonneg (hβ y) (hep y)) a
  have hocc' (a) (ha : a ∈ corners .d2 L G.q) :
      occupation .d2 (enlarged .d2 L G.q a) F ≤
        Heat.fiveEnergy .d2 R G.q F a + C * G.scale U 0^2 := by
    have h := hocc (le_trans (by decide : 3 ≤ 4) hc.even.1) G.grid hbig
      (by linarith only [hwidth] : 1 ≤ s₁) ha F
    rw [hF,mul_one,one_mul] at h
    rw [G.scale_base]
    exact h
  refine ⟨z,fun a => (hz a).1,fun a _ => by rw [G.scale_base]; exact (hz a).2,?_⟩
  intro r h10 hfit
  let O := G.dense s r
  let π := Exterior.law hq p l O
  have hπ : SurfaceLaw .d2 R w 10 G.q O π :=
    Exterior.shape G.grid hc.small hc.geometry.fine_small hc.geometry.surface (G.phase s .full) r
  have hf := G.planar_boundary_full hu hbuf hb.1 hs ho hn t hP hg (T := T) hT.positions h10 hfit
  have hgrid : IsGridUnion (cornerTorusGrid .d2 L G.q) O :=
    cornerTorusGrid_isGridUnion .d2 G.grid.divides
      (show G.core s .full r ⊆ corners .d2 L G.q from Finset.filter_subset _ _)
  have htrial := hcollar G F t π hr hw h42 hb.1.le hη.le (by linarith only [hηb,hη]) hd₁'
    h₁ hwc hε h10 hfit e hep hβ hf htrace (fun i => hrep O hgrid hπ _)
  have hcost := hfirst (C₂ := C₂) G hT hf hr hw hw3 hb.1.le hη hηb hA hM
  have hfee := G.planar_collar_nonnegative hw' hb.1 hr (mul_nonneg h₁ (by positivity : 0 ≤ 1+B))
    (by positivity : 0 ≤ C₁*H*3^Dim.d2.toNat + Cw) (fun a => (hz a).1) (G.boundarySet s r)
  have hprice := G.planar_physical_gain hu hb hbuf h₂ hC.le hw' h4 h21 h10 hfit
    (π := π) (fun _ hi => G.near_snapped hc.small hc.geometry.fine_small hi) hcT hcp hc₀
    hc.tolerance.1.le hc.tolerance.2 he hξ hξ₀ hfee hd₁ hd₂ hrates hs ho hn t hP hg hQ hT hβ htrace hocc' htrial
  unfold planarLeading at hlead
  unfold planarTail at htail
  exact add_prices hprice hcost (planar_cost_pair (r := r) G s hu z (fun a => (hz a).1) hlead htail)

end ExactHubbard.Layout
