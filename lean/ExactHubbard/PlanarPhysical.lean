-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarCombined
public import ExactHubbard.PlanarBracket
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Absorb CellSurface FixedU.Marginal
open Exterior (kept Price)
variable {L p l r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d2 L} {t : Draw .d2 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d2 L R w} {W : Window}
  {T : SpinTable .d2 L} {β : Sites .d2 L → ℝ}
variable {a z : Sites .d2 L} {U c₅ C : ℝ} {ψ : Vec .d2 L} {π : Law (Region .d2 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d2 L → Sites .d2 L → ℝ}
    {J : PlanarReplacements T} {Z : Region .d2 L}
variable {cost : Sites .d2 L → Fin T.n → ℝ}
    {K : Cells .d2 L (polaronR .d2 U) w}
open Leaf
variable {n : ℕ} {P : Recorded .d2 L n} {g : TJConf (V .d2 L) → ℝ}
    {fee : ℝ}

set_option maxHeartbeats 1800000 in
theorem planar_physical_gain {p₁ l₁ : ℕ} [NeZero p] [NeZero p₁] (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hbuf : buffer .d2 U ≤ G.q) (h₂ : 1 ≤ C₂) (hcap : 0 ≤ C)
    (hw : 0 < w) (h4 : 4*polaronR .d2 U ≤ (G.q:ℝ))
    (h21 : 21*w*polaronR .d2 U ≤ (G.q:ℝ))
    (hr : 10 ≤ r) (hrM : r+10 ≤ G.M)
    (hπ : ∀ I, 0 < π.weight I → G.NearDense s r I)
    (hcT : 0 < cT) (hcp : 0 < cp) (hc₀ : 0 < c₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (he : (1-δ)*ε ≤ δ/4)
    (hξ : 0 ≤ ξ) (hξ₀ : 0 ≤ ξ₀) (hf : 0 ≤ fee)
    (h₁ : 0 ≤ δ₁) (h₃ : 0 ≤ δ₂) (hrate : G.PlanarGainRates U b C₂ C cp cT c₀ δ₁ δ₂)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (t : Draw .d2 G.q)
    (hP : (G.cleared s t hu (Pure (d := .d2) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph 2 L) g)
    (hA : CubeBudget G.grid W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ₀ A)
    (hT : PlanarCost.Sample T p p₁ l l₁ G.q (projectedFamily (numbered P) g) (G.lowSide s t)ᶜ K W μ δ τ η)
    (hβ : ∀ a, 0 ≤ β a)
    (htrace : G.PlanarTraceBounds s t T K (projectedFamily (numbered P) g) (C₂+1) η δ₁ δ₂ β)
    (hocc : ∀ a ∈ corners .d2 L G.q,
      occupation .d2 (enlarged .d2 L G.q a) (projectedFamily (numbered P) g) ≤
      Heat.fiveEnergy .d2 (polaronR .d2 U) G.q (projectedFamily (numbered P) g) a +
        C * G.scale U 0^2)
    (hrep : Price W π T.ν
      (G.planeKeptPair s r (polaronR .d2 U) C₂ (projectedFamily (numbered P) g) T (G.lowSide s t)ᶜ)
      (polaronR .d2 U) μ ε ξ fee) :
    let R := polaronR .d2 U
    let Z := G.lowSide s t
    let F := projectedFamily (numbered P) g
    let e := PlanarCost.familyExcess p₁ l₁ G.q W R F
    let z := G.planeProfile K W η C₂ F (β+e) T Zᶜ
    7 * interface .d2 b (G.scale U 0) (gainConstant cT cp) * G.payment U s ψ +
      earningRate cT c₀ * (∑ a ∈ G.earns s r, z a) ≤
    G.planarBill s r p p₁ l l₁ W R μ δ τ C₂ π Z F +
      fee + nearDoublons (d := .d2) U (G.nearSites s) ψ / 128 + (ξ₀+ξ)*volume .d2 U L := by
  intro R Z F e z
  let B := Heat.hotCore .d2 L G.q G.M R C₂ (G.phase s .full) F r
  have hR := polaronR_pos .d2 hu
  obtain ⟨J,hJ,hpay⟩ := G.planar_layer_payment Zᶜ B hT hR hd hd' he hcT.le hξ hξ₀ hf hA hrep
  have hprice := G.planar_cold_prices hr hb hcp hR h4 (mul_pos hw hR) h21 hπ hA (Z := Zᶜ) (F := F) hJ
  have hu' : nsq F = 1 := projected_unit (d := .d2) (g := g) hg.sq_one _
  have htr : Tracks T P g := hT.positions
  have hl := fun a (ha : a ∈ G.contour s) =>
    G.conditioned hu hbuf t hn hP hg htr (Finset.mem_filter.mp ha).1 (G.contour_close ha)
  have H : G.PlanarSurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β (planeLocalShare T π A J) :=
    ⟨hu,hb,hw,hcp,hc₀,h₁,h₃,h₂,hcap,hr,hrM,hs,ho,hn,hu',hβ,hT.positions,fun a ha => ⟨hl a ha⟩,
      hocc,htrace,hprice⟩
  refine (H.combined e (fun _ => PlanarCost.familyExcess_nonneg ..) hcT hrate).trans ?_
  rw [show vol .d2 (polaronR .d2 U) (Finset.univ : Region .d2 L) =
    volume .d2 U L by rw [GlueAverage.vol_univ]; rfl] at hpay
  unfold planeShare at hpay
  dsimp only [planarBill,R,Z,F,B,e] at hpay ⊢
  linarith only [hpay]

end ExactHubbard.Layout
