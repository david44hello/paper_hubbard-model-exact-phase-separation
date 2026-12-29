-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.TurnBound
public import ExactHubbard.TurnCost
import all FixedU.GainResidualMesh
import all FixedU.GainTranslations
import all FixedU.GainComparison
import Mathlib

@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

open SquareTJ.CrudeGrad (Covers Labels RowFn cutSector)
open HubbardPlane (turn)

variable {L : ℕ} [NeZero L]

theorem residual_meshAt : ∃ C : ℝ, 5 ≤ C ∧ ∀ [Mesh] (L : ℕ) [NeZero L]
    (b l K : ℕ) (θ δ A T : ℝ) (F : Fam L) (W : Window),
    0 ≤ A → 0 ≤ T → kinG F ≤ T → 1 ≤ b → 8*b+4 ≤ L → (∀ Y, IsHoleFamily Y (F Y)) →
    0 < δ → δ ≤ 1/4 → 1 ≤ δ^3 * W.n → 1 ≤ W.n → 1 ≤ W.s → W.δ = 1/16 →
    5 ≤ l → 0 < wallK l → wallK l ≤ (δ/4)^2 → (l:ℝ)/(δ/4)^4 ≤ W.s →
    2^(W.n+3)*W.s ≤ L → 5*l ≤ L →
    Covers (amount (bothAt b l K θ (wallK l) F) Bill.noise) ((δ/4)^3*W.s*l*T) →
    ∑ v, wallBudget l v (wallK l) (8*b+4) F ≤ (L:ℝ)^2 * (δ/4*W.s*l*T) →
    ResidualAt (bothAt b l K θ (wallK l) F) A (δ/4) l W.s T
      (volumeMean (fun v => internalAt l v F b (min δ reserve))) →
    ∑ v, (meshQAt W l v F - internalAt l v F b (min δ reserve)) ≤
      (L:ℝ)^2 * (priceConstant A C * δ * T) := by
  obtain ⟨C,hC,h⟩ := mesh_le_costAt
  refine ⟨C,hC,?_⟩
  intro _ L _ b l K θ δ A T F W ha ht hkt hb hbl hf hd hd1 hn hn1 hs hδ hl hk hk1 hls hL h5 hN hW hres
  have hlr : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hsr : (0:ℝ) < W.s := by exact_mod_cast hs
  have hd0 : 0 < δ/4 := by positivity
  have hd2 : δ/4 ≤ 1 := by linarith
  have hκ : wallK l ≤ 1/4 := hk1.trans (by nlinarith)
  have hls' : (l:ℝ) ≤ δ/4 * W.s := by
    rw [div_le_iff₀ (by positivity)] at hls
    exact hls.trans (by rw [mul_comm]; gcongr; exact pow_le_of_le_one hd0.le hd2 (by norm_num))
  have hi := (internal_mean_leAt (by omega : 1 ≤ l) hb hbl hf (lt_min hd reserve_pos)
    ((min_le_left _ _).trans hd1) ((min_le_right _ _).trans
      (by unfold HubbardPlane.reserve; linarith only [turn_hi]))).trans hkt
  obtain ⟨e,j,he,hj,hij,hp⟩ := pay_residualAt hl (by omega) hk hκ ha hd2 hls' ht hi hf hres hN hW
  have hQ := h L b l K θ (wallK l) δ F W _ hd hd1 hn hn1 hs hδ hl hk hk1 hls hL
    (by omega) (three_cells (by omega) h5) hp
  have hC0 : 0 ≤ C := by linarith
  have hcost := cost_limitAt hd0 hd2 hC0 ha hlr hsr hls' hk.le hk1 ht he hj hi hij
  have hr := hQ.trans (mul_le_mul_of_nonneg_left hcost (sq_nonneg _))
  rw [mul_add,volume_cancel] at hr
  rw [Finset.sum_sub_distrib,sub_le_iff_le_add,add_comm]
  exact hr.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : δ/4 ≤ δ) (price_pos ha hC0).le) ht) (sq_nonneg _)))

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]
open Filter Topology

/-- Sufficient estimate in lattice units for each rectangular mesh.
The window and the amplitude family are fixed across the translations. -/
def TranslationBoundAt : Prop :=
  ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
    let c₁ : ℝ := 1/10
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = turn → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ [Mesh], 2*l ≤ L →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : ComplexWave .d2 L),
            let F := CrudeGrad.cutSector χ φ
            let nχ := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
            ∑ v : T2 L, (meshQAt W l v F + β * meshX l b_iso v F) ≤
              (L : ℝ)^2 * (kinG F + C * δ * (kinG F + holeG F / R^2 + nχ / (q:ℝ)^2))

theorem gain_of_translationsAt (h : TranslationBoundAt) : PositiveGain turn := by
  obtain ⟨β,C,hβ,hC,h⟩ := h
  refine ⟨β,C,hβ,hC,fun A hA δ hδ hd => ?_⟩
  obtain ⟨b₀,hb,hb'⟩ := h A hA δ hδ hd
  refine ⟨b₀,hb,fun b hble => ?_⟩
  filter_upwards [hb' b hble, eventually_ge_atTop (1 : ℝ)] with R hR hR1
  intro n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs p _ hp χ hχ hLip φ
  have hls : l ≤ s := by
    have hh : (l : ℝ) ≤ s := hlu.trans ((Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num :
      (1:ℝ) - 1/10 ≤ 1 - (1/10)/2)).trans hs.lower)
    exact_mod_cast hh
  have h4 : 4 * s ≤ L := (Nat.mul_le_mul_right s (show 4 ≤ 2^(n+3) by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(n+3) := Nat.pow_le_pow_right (by norm_num) (by omega))).trans hs.torus_size
  have hL : 3 ≤ L := by omega
  have h2 : 2*l ≤ L := by omega
  let F : Fam L := CrudeGrad.cutSector χ φ
  let N := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
  let B := kinG F + C * δ * (kinG F + holeG F / R^2 + N / (q:ℝ)^2)
  have hmean := draw_mean_le hp (fun M v =>
      @meshQAt _ L _ M W l v F + β * @meshX L _ M l b v F) B
    (fun M => @hR n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 χ hχ hLip φ)
  rw [Law.mean_add, Law.mean_scale] at hmean
  have hh := scale_back (by linarith : 0 < R) hmean
  erw [D_meshAt hL hp h2 W hWa R χ hχ φ, X_mesh hL hp h2 b χ φ]
  unfold weightedKinetic
  erw [← CrudeGrad.kinG_cut hL χ φ, ← CrudeGrad.holeG_cut χ φ]
  exact hh

end SquareTJ.Large31

namespace SquareTJ.Large31

open HubbardPlane (turn turn_lo turn_hi turn_nn turn_one transverse transverse_nn reserve reserve_pos)
variable [Turning]

open MeasureTheory WeakExchange WeakExchange.Outside WeakExchange.CellSurface WeakExchange.Flex
open SquareTJ SquareTJ.Statements2D
open HubbardCoexistence HubbardCoexistence.Phys HubbardFerro HubbardSurface
open HubbardDoping HubbardDoping.Spin
open HubbardDoping.Body hiding cellIdx fullCell freeBond weakBond droppedBond bondPhase amplAt
open HubbardPlane (torQbarAt T2 ee)
open scoped BigOperators ComplexConjugate Classical

variable {L p l : ℕ} [NeZero L] [NeZero p]
open Filter Topology

/-- Upper comparison of the measured quadratic form with the adjusted free
and regular terms in the energy. The internal tolerance shrinks near the upper endpoint. -/
def InternalBoundAt : Prop :=
  ∃ C : ℝ, 0 < C ∧
    let c₁ : ℝ := 1/10
    ∀ (C_lip : ℝ), 0 < C_lip →
    ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 4 →
      ∃ b₀ : ℕ, 2 ≤ b₀ ∧
      ∀ (b_iso : ℕ), b₀ ≤ b_iso →
        ∀ᶠ R : ℝ in atTop,
          ∀ (n₀ s₀ l q : ℕ), 1 ≤ δ ^ 3 * (n₀ : ℝ) → 1 ≤ l → 1 ≤ q →
            R ^ ((1 : ℝ) / 3 + c₁) ≤ (l : ℝ) → (l : ℝ) ≤ R ^ (1 - c₁) →
            R ≤ (q : ℝ) →
          ∀ (W : Window), W.n = n₀ → W.s = s₀ → W.α = turn → W.δ = 1 / 16 →
          ∀ (L : ℕ) [NeZero L], IsEvenTorusSize L → Eq31Pointwise c₁ R n₀ s₀ L →
          ∀ [Mesh], 2*l ≤ L → 8*b_iso+4 ≤ L →
          ∀ (χ : Sites .d2 L → ℝ) (hχ : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1),
            (∀ x y, (torusGraph 2 L).Adj x y → |χ x - χ y| ≤ C_lip / (q : ℝ)) →
          ∀ (φ : ComplexWave .d2 L),
            let F := CrudeGrad.cutSector χ φ
            let nχ := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
            ∑ v : T2 L, (meshQAt W l v F - internalAt l v F b_iso (min δ reserve)) ≤
              (L : ℝ)^2 * (C * δ * (kinG F + holeG F / R^2 + nχ / (q:ℝ)^2))

lemma gain_sumAt {V : Type} [Fintype V] (q t X : V → ℝ) (k e : ℝ)
    (ht : ∀ v, t v + reserve * X v ≤ k)
    (hq : ∑ v, (q v - t v) ≤ (Fintype.card V : ℝ) * e) :
    ∑ v, (q v + reserve * X v) ≤ (Fintype.card V : ℝ) * (k + e) := by
  have ha : ∑ v, (q v + reserve * X v) ≤ ∑ v, (k + (q v - t v)) :=
    Finset.sum_le_sum fun v _ => by linarith only [ht v]
  conv at ha => rhs; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add]
  exact ha.trans (add_le_add le_rfl hq)

theorem translations_of_internalAt (h : InternalBoundAt) : TranslationBoundAt := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨reserve,C,reserve_pos,hC,fun A hA δ hδ hd => ?_⟩
  obtain ⟨b₀,hb,hb'⟩ := h A hA δ hδ hd
  refine ⟨b₀,hb,fun b hble => ?_⟩
  have hbig : ∀ᶠ R : ℝ in atTop,
      ((8*b+4:ℕ):ℝ) ≤ R ^ ((1:ℝ)/3+1/10) :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3+1/10)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hb' b hble,hbig] with R hR hR'
  intro n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 χ hχ hLip φ
  have hL : 8*b+4 ≤ L := by
    have h0 : 8*b+4 ≤ l := by exact_mod_cast hR'.trans hll
    omega
  have hh := @hR n s l q hn hl hq hll hlu hrq W hWn hWs hWa hWd L _ hev hs M h2 hL χ hχ hLip φ
  let F : Fam L := CrudeGrad.cutSector χ φ
  let N := occupation .d2 (thicken .d2 R (Finset.univ.filter fun x => χ x ≠ 0)) φ
  let E := C * δ * (kinG F + holeG F / R^2 + N / (q:ℝ)^2)
  have hc : (Fintype.card (T2 L) : ℝ) = (L:ℝ)^2 := by simp [ZMod.card]
  have ht (v : T2 L) := internal_keeps_XAt l v F b (min δ reserve) hl (by omega) hL
    (CrudeGrad.cutSector_valid χ φ) (lt_min hδ reserve_pos) ((min_le_left _ _).trans hd)
    ((min_le_right _ _).trans (by unfold HubbardPlane.reserve; linarith only [turn_hi]))
  have ht' := gain_sumAt (fun v => meshQAt W l v F) (fun v => internalAt l v F b (min δ reserve))
    (fun v => meshX l b v F) (kinG F) E ht
  rw [hc] at ht'
  exact ht' hh

theorem gain_of_internalAt (h : InternalBoundAt) : PositiveGain turn :=
  gain_of_translationsAt (translations_of_internalAt h)

end SquareTJ.Large31
