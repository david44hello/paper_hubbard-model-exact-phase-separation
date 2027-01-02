-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarCombine
public import ExactHubbard.Dense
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

open CellSurface
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadOutside2D SquareTJ.Leaf2D
open PlanarCost

/-- The same observables and all thresholds of Dense2D on tori whose
side is a multiple of the dyadic period. The block side q must satisfy q ≥ 2, q/R ∈ [Cw,S], q ∣ L and K.k ∣ q. The dyadic period condition is on L. -/
def Aligned2D (b C₀ α c₀ : ℝ) : Prop :=
  ∃ C₂_floor : ℝ, 1 ≤ C₂_floor ∧
    ∀ (C₂ : ℝ), C₂_floor ≤ C₂ →
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
    ∀ (w : ℝ), C₁ ≤ w →
    ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
    ∀ (η : ℝ), 0 < η → η ≤ η₀ →
    ∃ Cw : ℝ, 1000 * w ≤ Cw ∧
    ∀ (n₀ : ℕ), Cw ≤ (n₀ : ℝ) →
    ∀ (τ : ℝ), 0 < τ →
    ∀ (S : ℝ), Cw ≤ S →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop,
      let R := polaronR .d2 U
      ∀ αZ ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction .d2, Z.Bounds U C₀ αZ →
      ∀ H : Contacts Z U b,
      let l := smallCellSide2D R;
      let l₁ := largeCellSide2D R c₀ w;
      ∀ (s₀ q : ℕ) (hq : 2 ≤ q), (q : ℝ) / R ∈ Set.Icc Cw S →
      ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = α → W.δ = 1 / 16 →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → CorrectPeriod R ρ L →
        Eq31Pointwise (1 / 10) R n₀ s₀ L →
      ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
      ∀ (p p₁ : ℕ) [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
      ∀ (O : Region .d2 L),
        (∃ S_O ⊆ corners .d2 L q, O = S_O.biUnion (cube q)) →
        let π_I := Exterior.law hq p l O;
        SurfaceLaw .d2 R w 10 q O π_I →
      ∀ (pL ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
      Lowest Z U H.a₀ H.m L pL →
      ∀ κ : V .d2 L → ℝ, (∀ x, κ x ∈ Set.Icc (0:ℝ) (U/4)) →
      ∀ f g₀ : Ensemble .d2 L,
      g₀.energy Z U H.a₀ H.m Finset.univ 0 ≤ (-pL + ε) * volume .d2 U L →
      ∃ (n n' : ℕ) (ψ : Recorded .d2 L n) (φ : Recorded .d2 L n'),
        f.RecordedBy ψ ∧ g₀.RecordedBy φ ∧
        let Ψ := ψ.waves g
        let Φ := φ.waves g
        let QO := surfaceCubes .d2 q O;
        let s₁ := (q : ℝ) / R;
        let γ₂ := Planar.gamma p p₁ l l₁ q W K τ η C₂ Ψ;
        (-pL) * π_I.mean (fun I => vol .d2 R I) -
          ε * vol .d2 R (Finset.univ : Region .d2 L) -
          (C₁ / w + C₁ * Planar.ref p l q K τ η Φ true + Cw * Planar.ref p l q K τ η Φ false +
            Cw * Planar.refExcess p₁ l₁ q W R Φ) * s₁ * (QO.card : ℝ) -
          (C₁ / s₁) * (∑ Q ∈ QO, Planar.measured p l K τ η Ψ (enlarged .d2 L q Q) true) -
          (Cw / s₁) * (∑ Q ∈ QO, min (γ₂ Q) (s₁ ^ 2)) ≤
        π_I.mean (denseRhs f Z U H.a₀ H.m αZ C₁ κ)

set_option maxHeartbeats 4200000 in
theorem planar_of_gain {C₀ b α c₀ : ℝ} (hc : 0 < C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hα : α < 1/(Real.pi-1)) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1/100)
    (hgain : PositiveGain α) : Aligned2D b C₀ α c₀ := by
  refine ⟨1,le_rfl,?_⟩
  intro C₂ h₂
  obtain ⟨c,_,h⟩ := supplied_tori_of_gain hα hgain hc (zero_le_one.trans h₂) hb hc₀ hc₁
  let C₁ := max 544 (c+1)
  have hh : 544 ≤ C₁ ∧ c+1 ≤ C₁ := max_le_iff.mp le_rfl
  refine ⟨C₁,by linarith only [hh.1],?_⟩
  intro w hw
  have hw0 : 0 < w := by linarith only [hh.1,hw]
  obtain ⟨ρ,η₀,hr,he,h'⟩ := h w (by linarith only [hh.2,hw])
  refine ⟨ρ,η₀,hr,he,?_⟩
  intro η hη hη'
  obtain ⟨a,N,ε₀,ha,_,hε,h''⟩ := h' η ⟨hη,hη'⟩
  let Cw := max a (N:ℝ)
  have hw' : a ≤ Cw ∧ (N:ℝ) ≤ Cw := max_le_iff.mp le_rfl
  refine ⟨Cw,ha.trans hw'.1,?_⟩
  intro n hn τ hτ S hS
  have hN : N ≤ n := Nat.cast_le.mp (hw'.2.trans hn)
  refine ⟨ε₀,hε,?_⟩
  filter_upwards [h'' S (hw'.1.trans hS) n hN τ hτ,eventually_gt_atTop (0:ℝ)] with U hU hu
  intro R ε he' Z hZ H l l₁ s₀ q hq hs W hWn hWs hWα hWδ
  have hi := hU ε he' Z hZ H q hq ⟨hw'.1.trans hs.1,hs.2⟩ W hWn hWα hWδ
  filter_upwards [hi] with L hL
  intro inst ht hd hper heq K hk hK p p₁ instp instp₁ hp hp₁ O hO π hπ
    pL ξ hξ hξ' g hg hmin v hv f f' hf'
  obtain ⟨k,j,ψ,φ,hψ,hφ,hz⟩ := hL ht hd hper (hWs.symm ▸ heq)
    K hk hK p p₁ hp hp₁ O hO hπ g hg v hv pL ξ hmin ⟨hξ,hξ'⟩ f f' hf'
  refine ⟨k,j,ψ,φ,hψ,hφ,?_⟩
  have hbnd := price_enlarge hh.2 hw'.1 (polaronR_pos .d2 hu) hw0
    p p₁ l l₁ q W K O τ η C₂ g ψ φ
  have hcoef : 272*(Dim.d2.toNat : ℝ) ≤ C₁ :=
    le_trans (by norm_num [Dim.toNat] : 272*(Dim.d2.toNat : ℝ) ≤ 544) hh.1
  have hvol : vol .d2 R (Finset.univ : Region .d2 L) = volume .d2 U L := by
    rw [GlueAverage.vol_univ]; rfl
  dsimp only
  rw [hvol,← sub_add_eq_sub_sub,← sub_add_eq_sub_sub,← add_assoc]
  exact (sub_le_sub_left hbnd _).trans (hz.trans (dense_monotone hcoef _ _ _ _ _ _ _ _))

theorem planar_aligned {C₀ b c₀ : ℝ} (hc : 0 < C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1/100) : Aligned2D b C₀ alphaMin2D c₀ := by
  have hα : alphaMin2D < 1/(Real.pi-1) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi - 1)]
    unfold alphaMin2D
    linarith only [Real.pi_lt_d4]
  exact planar_of_gain hc hb hα hc₀ hc₁ square_gain

end ExactHubbard.Coherent
