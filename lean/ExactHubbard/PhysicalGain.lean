-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.CombinedGain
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
variable {L p l r : ℕ} [NeZero L] (G : Layout .d3 L) {s : G.Record}
  {ι : Type} [Fintype ι] {F : Heat.Family ι .d3 L} {t : Draw .d3 G.q}
  {R w b μ τ η δ C₂ C₁ Cw ξ ε : ℝ} {D : Cells .d3 L R w} {W : Window}
  {T : SpinTable .d3 L} {β : Sites .d3 L → ℝ}
variable {a z : Sites .d3 L} {U c₅ C : ℝ} {ψ : Vec .d3 L} {π : Law (Region .d3 L)}
variable {cT cp c₀ ξ₀ δ₁ δ₂ : ℝ} {A : WeakExchange.Pair .d3 L → Sites .d3 L → ℝ}
    {J : Replacements T} {Z : Region .d3 L}
variable {cost : Sites .d3 L → Fin T.n → ℝ}
    {K : Cells .d3 L (polaronR .d3 U) w}
open Leaf
variable {n : ℕ} {P : Recorded .d3 L n} {g : TJConf (V .d3 L) → ℝ}
    {fee : ℝ}

set_option maxHeartbeats 1800000 in
theorem physical_gain (hu : 0 < U) (hb : b ∈ Set.Ioc (0:ℝ) (1/8))
    (hbuf : buffer .d3 U ≤ G.q) (h₂ : 1 ≤ C₂) (hcap : 0 ≤ C)
    (hw : 0 < w) (h4 : 4*polaronR .d3 U ≤ (G.q:ℝ))
    (h21 : 21*w*polaronR .d3 U ≤ (G.q:ℝ))
    (hr : 10 ≤ r) (hrM : r+10 ≤ G.M)
    (hp : CellParams L p l) (hτ : 0 < τ) (hπ : ∀ I, 0 < π.weight I → G.NearDense s r I)
    (hcT : 0 < cT) (hcp : 0 < cp) (hc₀ : 0 < c₀)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (he : (1-δ)*ε ≤ δ/4)
    (hξ : 0 ≤ ξ) (hξ₀ : 0 ≤ ξ₀) (hf : 0 ≤ fee)
    (h₁ : 0 ≤ δ₁) (h₃ : 0 ≤ δ₂) (hrate : G.GainRates U b C₂ C cp cT c₀ δ₁ δ₂)
    (hs : s ∈ G.leaves) (ho : G.onLeaf U b c₅ s ψ) (hn : ‖ψ‖ = 1) (t : Draw .d3 G.q)
    (hP : (G.cleared s t hu (Pure (d := .d3) ψ hn)).RecordedBy P)
    (hg : IsLocalGauge (torusGraph 3 L) g)
    (hA : CubeBudget G.grid W (fun _ : Unit => K) μ η C₂ b cT cp c₀ ξ₀ A)
    (hT : T.Realizes G hp hτ (G.lowSide s t)ᶜ (projectedFamily (numbered P) g) K W μ δ η)
    (hβ : ∀ a, 0 ≤ β a)
    (htrace : G.TraceBounds s t T K (projectedFamily (numbered P) g) (C₂+1) η δ₁ δ₂ β)
    (hocc : ∀ a ∈ corners .d3 L G.q,
      occupation .d3 (enlarged .d3 L G.q a) (projectedFamily (numbered P) g) ≤
      Heat.fiveEnergy .d3 (polaronR .d3 U) G.q (projectedFamily (numbered P) g) a +
        C * G.scale U 0^3)
    (hrep : Price W π T.ν
      (G.keptPair s r (polaronR .d3 U) C₂ (projectedFamily (numbered P) g) T (G.lowSide s t)ᶜ)
      (polaronR .d3 U) μ ε ξ fee) :
    let R := polaronR .d3 U
    let Z := G.lowSide s t
    let F := projectedFamily (numbered P) g
    let B := Heat.hotCore .d3 L G.q G.M R C₂ (G.phase s .full) F r
    let z := G.profile K W η C₂ F β T Zᶜ
    7 * interface .d3 b (G.scale U 0) (gainConstant cT cp) * G.payment U s ψ +
      earningRate cT c₀ * (∑ a ∈ G.earns s r, z a) ≤
    G.meshBill hp W R μ δ τ Z F B π +
      heatPayment .d3 (M := G.M) (r := r) G.grid R C₂ (G.phase s .full) F +
      fee + nearDoublons (d := .d3) U (G.nearSites s) ψ / 128 + (ξ₀+ξ)*volume .d3 U L := by
  intro R Z F B z
  have hR := polaronR_pos .d3 hu
  obtain ⟨J,hJ,hpay⟩ := G.layer_payment hp hτ Zᶜ B hT hR hd hd' he hcT.le hξ hξ₀ hf hA hrep
  have hprice := G.cold_prices hr hb hcp h4 (mul_pos hw hR) h21 hπ hA (Z := Zᶜ) (F := F) hJ
  have hu' : nsq F = 1 := projected_unit (d := .d3) (g := g) hg.sq_one _
  have htr : Tracks T P g := hT.positions
  have hl := fun a (ha : a ∈ G.contour s) =>
    G.conditioned hu hbuf t hn hP hg htr (Finset.mem_filter.mp ha).1 (G.contour_close ha)
  have H : G.SurfaceData s r U b c₅ C₂ C ψ F t K W η cp c₀ δ₁ δ₂ T β (localShare T π A J) :=
    ⟨hu,hb,hw,hcp,hc₀,h₁,h₃,h₂,hcap,hr,hrM,hs,ho,hn,hu',hβ,hT.positions,fun a ha => ⟨hl a ha⟩,
      hocc,htrace,hprice⟩
  refine (H.combined hcT hrate).trans ?_
  rw [compl_compl,show vol .d3 (polaronR .d3 U) (Finset.univ : Region .d3 L) =
    volume .d3 U L by rw [GlueAverage.vol_univ]; rfl] at hpay
  unfold share at hpay
  dsimp only [R,Z,F,B] at hpay ⊢
  linarith only [hpay]

end ExactHubbard.Layout
