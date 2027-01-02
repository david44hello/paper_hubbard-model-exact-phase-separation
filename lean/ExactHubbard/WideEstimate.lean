-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.WideDirection
public import ExactHubbard.WideCharges
public import SquareTJ.WideCellJoin2D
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

namespace PlanarCost
open MeasureTheory Join Restore Whitney HotCubes CrudeApply.Strip
open WeakExchange.Geometry WeakExchange.CellSurface
open WeakExchange.JointHotCut (Output areaCost wallCost nearHops hops)
open SquareTJ SquareTJ.Statements2D SquareTJ.WideJoin2D SquareTJ.WideCells2D SquareTJ.WideFull2D
open SquareTJ.Wide.Hot
open HubbardTexture (sq2)
open scoped ComplexOrder
open SquareTJ.Wide.Local SquareTJ.Wide.SingleLocal SquareTJ.WideStrip2D
open SquareTJ.Wide.Near

def LocalPrices : Prop :=
  ∀ {L p l : ℕ} [NeZero L] [NeZero p] {I : Region .d2 L}
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (hi : I.Nonempty) (hpart : ∀ D : CellIndex .d2 p, partCell P D ⊆ I ∨ partCell P D ⊆ Iᶜ)
    {κ : Type} [Fintype κ] {f : Family κ L} (hf : nsq f = 1)
    {ς : ℝ}, 0 < ς → ς < 1 → ∀ (ζ R : ℝ) (kc : ℕ) (Y : Region .d2 L),
    let E := exteriorBoxesOfPartDraw hp h2l P hi hpart
    let s := E.noRead 1 hf
    Integrable (fun ω => wideLocal s ω ς ζ R kc Y) (readMeasure I 1 ∅ ↥E.family) ∧
    (∫ ω, wideLocal s ω ς ζ R kc Y ∂readMeasure I 1 ∅ ↥E.family) ≤ stripSum ς ζ R kc P I Y f

def StripPrices : Prop :=
  ∀ {L p l q kc : ℕ} [NeZero L] [NeZero p] {R w ς ζ : ℝ} {O I : Region .d2 L}
    (hp : CellParams L p l) (h2l : 2 * l ≤ L) (P : PartDraw .d2 L p l)
    (hi : I.Nonempty) (hpart : ∀ D : CellIndex .d2 p, partCell P D ⊆ I ∨ partCell P D ⊆ Iᶜ)
    {κ : Type} [Fintype κ] {f : Family κ L} (hf : nsq f = 1),
    0 < ς → ς < 1 → 0 < q → q ∣ L → 0 < R → 1 ≤ 10*w*R → 4*ζ ≤ 10*w →
    ExceptionMap.Localized R w q O I →
    let E := exteriorBoxesOfPartDraw hp h2l P hi hpart
    R^2 * (∫ ω, sideWideStrip (E.noRead 1 hf) R ζ ς kc ω ∂readMeasure I 1 ∅ ↥E.family) ≤
      ∑ Q ∈ surfaceCubes .d2 q O, R^2 * stripSum ς ζ R kc P I (cube q Q) f

def LocalComparison (C₀ c₀ : ℝ) : Prop :=
  ∀ ς : ℝ, 0 < ς → ς ≤ 1 / 4 →
  ∃ a c w₀ : ℝ, 0 ≤ a ∧ 1 ≤ c ∧ 24 ≤ w₀ ∧
  ∀ w : ℝ, w₀ ≤ w →
  ∃ θ b δμ : ℝ, 0 < θ ∧ 2 * θ < rhoStarConst .d2 ∧ 0 ≤ b ∧ 0 < δμ ∧
  ∀ S : ℝ, 0 < S →
  ∀ᶠ R : ℝ in atTop,
    let l := smallCellSide2D R
    let ζ := c₀ / w
    ∀ (q kc : ℕ), 2 ≤ q → 1000 * w ≤ (q : ℝ) / R → (q : ℝ) / R ≤ S →
      ς * ζ * R / 2 ≤ ((2 ^ kc : ℕ) : ℝ) → ((2 ^ kc : ℕ) : ℝ) ≤ ς * ζ * R → 2 ^ kc ∣ q →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L →
    ∀ (K : Cells .d2 L R w), K.k ∣ q → K.offset = 0 →
    ∀ (p : ℕ) [NeZero p], CellParams L p l →
    ∀ T : ℕ, 10 * w * R ≤ (T : ℝ) → (T : ℝ) ≤ 11 * w * R →
    ∀ S_O : Region .d2 L, S_O ⊆ corners .d2 L q →
    ∀ {U m p₀ ε a₀ b₀ : ℝ} {Z : Interaction .d2}, AllowedAt Z L U C₀ b₀ ε m →
      Lowest Z U a₀ m L p₀ → 300000 ≤ U →
    ∀ (v : TJConf (V .d2 L) → ℝ), IsLocalGauge (torusGraph 2 L) v →
      |a₀ - exchangeDensity 2| ≤ ε → R = polaronR .d2 U →
    ∀ k : V .d2 L → ℝ, (∀ x, k x ∈ Set.Icc (0:ℝ) (U/4)) →
    let μ := reducedSlope .d2 U m C₀
    |μ - kappaConst .d2| ≤ δμ →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (f : Family κ L) (g : Family κ' L),
    nsq f = 1 → nsq g = 1 →
    ∀ (t : ShiftDraw .d2 q) (P P' : PartDraw .d2 L p l),
      let O := S_O.biUnion (cube q)
      let I := snappedBoundary p l O (CellSurface.shiftSite t) P
      let J := snappedBoundary p l (Geometry.outerSet T O) (CellSurface.shiftSite t) P'
      I.Nonempty → J.Nonempty →
      SectorMixture f → SectorMixture g →
      ∀ {X Y : Ensemble .d2 L}, Records v X f → Records v Y g →
      margin (d := .d2) U p₀ C₀ ε k I J ≤
        X.energy Z U a₀ m I k + chargeEdge U X I +
        (Y.energy Z U a₀ m J 0 + chargeEdge U Y J) +
        (firstCharge p l q kc K ς ζ θ a c b P O I f + secondCharge p l q kc K ς ζ θ c b P' O J g +
          bulkError R μ I J + bondFee .d2 R I J)

set_option maxHeartbeats 3400000 in
theorem local_comparison {C₀ c₀ : ℝ} (hlocal : LocalPrices) (hstrip : StripPrices)
    (h0 : 0 < c₀) (h1 : c₀ ≤ 1/100) : LocalComparison C₀ c₀ := by
  have hcell : CellPrices2D := SquareTJ.Wide.Cell.cellPrices2D
  intro ς hς hς4
  let M := kappaConst .d2 + 1
  let tA := FullCharge.totalAreaFactor .d2 24
  let sh := FullKeepMany.shellFactor .d2 24
  let tH := ForcedFull.totalHotFactor .d2 24
  let N := 2 * nearConst .d2
  let a := max 0 (areaCost .d2 M + hotArea .d2 C₀ 1 + tH)
  let c := max 1 (max N (max tA sh))
  have hcN : N ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcA : tA ≤ c := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcS : sh ≤ c := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a, c, 24, le_max_left _ _, le_max_left _ _, le_rfl, ?_⟩
  intro w hw
  have hw0 : 0 < w := by linarith
  have hζ0 : 0 < c₀ / w := div_pos h0 hw0
  have hζw : c₀ / w * w ≤ 1 / 100 := by rw [div_mul_cancel₀ _ hw0.ne']; exact h1
  have hζ1 : c₀ / w ≤ 1 / 100 := (div_le_self h0.le (by linarith)).trans h1
  obtain ⟨θ, b, δ, R₀, hθ, hb, hδ, hR₀, hρ, hprice⟩ :=
    hcell hw hς (by linarith : ς < 1) hζ0 hζw
  refine ⟨θ, b, min δ 1, hθ, hρ, hb, lt_min hδ one_pos, ?_⟩
  intro S _
  obtain ⟨R₁, _, hjoin⟩ := wide_direction M
  filter_upwards [eventually_ge_atTop (max (max R₀ R₁) (max 3 (1 / (c₀ / w)))), small_lengths hw]
    with R hR hlen
  intro l ζ q kc hq2 hqlo _ hklo hkhi hkq
  filter_upwards [eventually_gt_atTop (2 * q)] with L h2q
  intro _ ht hd K _ _ p _ hp T hTlo hThi S_O hS_O U m p₀ ε a₀ b₀ Z hA hmin hU v hv ha hrU k hk μ hμ
    κ κ' _ _ f g hf hg t P P' O I J hI hJ h₁ h₂ X Y hX hY
  have he1 := hA.small.2
  obtain ⟨⟨hR0, hR1⟩, hR3, hRζ⟩ := (show (R₀ ≤ R ∧ R₁ ≤ R) ∧ 3 ≤ R ∧ 1 / (c₀ / w) ≤ R by
    simpa only [max_le_iff] using hR)
  obtain ⟨hwl, hlw⟩ := hlen
  have hr : 0 < R := by linarith
  have hμ1 : |μ - kappaConst .d2| ≤ δ := hμ.trans (min_le_left _ _)
  have hμM : μ ≤ M := by
    have := (abs_le.mp (hμ.trans (min_le_right _ _))).2
    change μ ≤ kappaConst .d2 + 1
    linarith
  have hqR : 1000 * w * R ≤ (q : ℝ) := (le_div_iff₀ hr).mp hqlo
  have hwRge : 24 * R ≤ w * R := mul_le_mul_of_nonneg_right hw hr.le
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  have hlR : (l : ℝ) ≤ R := by
    have h2 : (2 * (l : ℝ) + 6) * 1 ≤ (2 * (l : ℝ) + 6) * w :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : (2 * (l : ℝ) + 6) * w ≤ R := hlw
    linarith only [h2, h3, hl0]
  have h2qR : 2 * (q : ℝ) < L := by exact_mod_cast h2q
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hq0 : 0 < q := by omega
  have h8 : 8 * l ≤ q := by
    exact_mod_cast (show (8 : ℝ) * l ≤ q by linarith only [hlR, hqR, hwRge, hr])
  have hl2L : 2 * l + 2 ≤ L := by
    exact_mod_cast (show 2 * (l : ℝ) + 2 ≤ L by linarith only [hlR, hqR, hwRge, hR3, h2qR])
  have h2l : 2 * l ≤ L := by omega
  have hlT : l ≤ T := by
    exact_mod_cast (show (l : ℝ) ≤ T by linarith only [hlR, hTlo, hwRge, hr])
  have h16 : 16 * T ≤ q := by
    exact_mod_cast (show (16 : ℝ) * T ≤ q by linarith only [hThi, hqR, hwRge, hr])
  have hcol1 : 10 * w * R + 6 * (l : ℝ) ≤ q := by linarith only [hlR, hqR, hwRge, hr]
  have hcol2 : 10 * w * R + 3 * ((T + 2 * l : ℕ) : ℝ) ≤ q := by
    push_cast
    linarith only [hlR, hqR, hwRge, hr, hThi]
  have hRL : R ≤ (L : ℝ) := by linarith only [hqR, hwRge, hr, h2qR]
  have hwR64 : 64 ≤ w * R := by linarith only [hwRge, hR3]
  have hwRL : w * R ≤ 32 * L := by linarith only [hqR, hwRge, hr, h2qR]
  have hgap : 8 * w * R + 4 * R + 4 * l ≤ T + (3 : ℝ) := by
    linarith only [hTlo, hwRge, hlR, hr]
  have hz5 : 1 ≤ 5 * ζ * R := by
    have h2 : 1 ≤ R * (c₀ / w) := (div_le_iff₀ hζ0).mp hRζ
    change 1 ≤ 5 * (c₀ / w) * R
    linarith only [h2]
  have hz4 : 4 * ζ + 1 / R ≤ 1 := by
    have h2 : 1 / R ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hR3
    change 4 * (c₀ / w) + 1 / R ≤ 1
    linarith only [h2, hζ1]
  obtain ⟨A, hμ0, hside⟩ := hprice hR0 le_rfl hμ1 h2q hd (by linarith only [hqR, hwRge, hr])
    hwl hlw (hkq.trans hd) hklo hkhi
  have hg1 : GoodSurface R w q O I := first_surface hp hq0 hd h8 hcol1 hS_O t P
  have hg2 : GoodSurface R w q O J := second_surface hp hq0 hd hlT h16 hcol2 hS_O t P'
  have hcI := snappedBoundary_cells hp h2l O (CellSurface.shiftSite t) P
  have hcJ := snappedBoundary_cells hp h2l (outerSet T O) (CellSurface.shiftSite t) P'
  have hokI : DrawOK p l P I f := ⟨hp, h2l, hI, hcI, hf⟩
  have hokJ : DrawOK p l P' J g := ⟨hp, h2l, hJ, hcJ, hg⟩
  let E := exteriorBoxesOfPartDraw hp h2l P hI hcI
  let E' := exteriorBoxesOfPartDraw hp h2l P' hJ hcJ
  let s := E.noRead 1 hf
  let r := E'.noRead 1 hg
  let Q := fun z => stripSum ς ζ R kc P I (cube q z) f
  let B := cubeB (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let V := cubeV (readMeasure I 1 ∅ ↥E.family) s.mass K θ q I s.pair
  let H := hotCubes .d2 q R O Q B
  have hHX : H ⊆ surfaceCubes .d2 q O := hotCubes_subset_surfaceCubes q R O Q B
  obtain ⟨hint, hFm⟩ := (hside E s K O hg1.1 hg1.2.1 hg1.2.2).2 H hHX
  have hwide : Wide R (2 * w) I J := draw_wide hp O (CellSurface.shiftSite t) P P' hI hJ hr
    (by linarith only [hgap, hr])
  have hdeep : deepSites R w ζ J ⊆ layer I J := by
    rw [layer_comm I J]
    exact deep_layer hw0 hwide.symm
  have hGm := (hside E' r K O hg2.1 hg2.2.1 hg2.2.2).1 I J hdeep Finset.inter_subset_right
  have hE := hjoin hR1 hA hmin ht hU v hv ha hrU k hk hμM hμ0 A hζ1 (by linarith) hz4 hz5 hp h2l
    (by linarith only [hqR, hwRge, hr]) h8 hd h2q hcol1 hRL hwR64 hwRL hgap S_O hS_O K f g hf hg
    t P P' hI hJ hg2.2.2 hint hFm hGm h₁ h₂ (X := X) (Y := Y) hX hY
    (fun z => hlocal hp h2l P hI hcI hf A.hς A.small ζ R kc (cube q z))
    (hstrip hp h2l P' hJ hcJ hg A.hς A.small hq0 hd hr
      (by linarith only [hwR64]) (by linarith only [hζ1,hw]) hg2.2.2)
  have harea : (areaCost .d2 M + hotArea .d2 C₀ ε) + tH ≤ a := by
    refine le_trans ?_ (le_max_right _ _)
    have hh : hotArea .d2 C₀ ε ≤ hotArea .d2 C₀ 1 := by
      unfold hotArea clipCost
      have := hotSlabVolConst_pos .d2
      gcongr
    exact add_le_add (add_le_add le_rfl hh) le_rfl
  have hs0 : (0 : ℝ) ≤ (q : ℝ) / R := by positivity
  have hpow : ((q : ℝ) / R) ^ (Dim.d2.toNat - 1) = (q : ℝ) / R := by simp [Dim.toNat]
  have hQn : ∀ z, 0 ≤ R ^ 2 * Q z := fun z =>
    mul_nonneg (sq_nonneg R) (stripSum_nn ς ζ R kc P I (cube q z) f)
  have hVn : ∀ z, 0 ≤ V z := fun z =>
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw0.le K θ q I s.pair z
  have hdB : ∀ z, drawBad p l q K θ P I f z = B z := fun z => by
    unfold drawBad
    rw [dite_eq_left hokI]
    rfl
  have hdV : ∀ z, drawEmpty p l q K θ P I f z = V z := fun z => by
    unfold drawEmpty
    rw [dite_eq_left hokI]
    rfl
  have hcold : coldCubes .d2 q R O Q B = surfaceCubes .d2 q O \ H := by
    ext z
    simp only [coldCubes, H, hotCubes, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfirst : (areaCost .d2 M + hotArea .d2 C₀ ε) * ((q : ℝ) / R) * (H.card : ℝ) +
        R ^ 2 * (2 * nearConst .d2 * ∑ z ∈ coldCubes .d2 q R O Q B, Q z) +
        ((∑ z ∈ H, hotAreaPrice s K q θ z) +
          ∑ z ∈ surfaceCubes .d2 q O \ H, coldPrice s K q θ b z) ≤
      firstCharge p l q kc K ς ζ θ a c b P O I f := by
    have h := sum_hotCharge (aC := areaCost .d2 M + hotArea .d2 C₀ ε) (N := N) (tA := tA) (sh := sh) (tH := tH)
      (a := a) (c := c) (b := b) (w := w) (s := (q : ℝ) / R) hHX (fun z => R ^ 2 * Q z) B V hw0 hs0
      (zero_le_one.trans (le_max_left _ _))
      (fun z hz => ((mem_hotCubes_iff q R O Q B z).mp hz).2)
      (fun z hz hh => by
        obtain ⟨hzX, hzH⟩ := Finset.mem_sdiff.mp hz
        exact hzH ((mem_hotCubes_iff q R O Q B z).mpr ⟨hzX, hh⟩))
      hQn hVn harea hcN hcA hcS
    unfold firstCharge
    simp only [hdB, hdV]
    refine le_trans (le_of_eq ?_) h
    rw [hcold, Finset.mul_sum (s := surfaceCubes .d2 q O \ H) (f := fun z => R ^ 2 * Q z)]
    simp only [hotAreaPrice, coldPrice, hpow, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
      (Finset.sum_congr rfl fun z _ => ?_)) rfl
    change R ^ 2 * (2 * nearConst .d2 * Q z) = 2 * nearConst .d2 * (R ^ 2 * Q z)
    ring
  let B' := cubeB (readMeasure J 1 ∅ ↥E'.family) r.mass K θ q J r.pair
  let V' := cubeV (readMeasure J 1 ∅ ↥E'.family) r.mass K θ q J r.pair
  have hQn' : ∀ z, 0 ≤ R ^ 2 * stripSum ς ζ R kc P' J (cube q z) g := fun z =>
    mul_nonneg (sq_nonneg R) (stripSum_nn ς ζ R kc P' J (cube q z) g)
  have hVn' : ∀ z, 0 ≤ V' z := fun z =>
    cubeV_nonneg _ (fun _ => nsqSide_nonneg _) hw0.le K θ q J r.pair z
  have hdB' : ∀ z, drawBad p l q K θ P' J g z = B' z := fun z => by
    unfold drawBad
    rw [dite_eq_left hokJ]
    rfl
  have hdV' : ∀ z, drawEmpty p l q K θ P' J g z = V' z := fun z => by
    unfold drawEmpty
    rw [dite_eq_left hokJ]
    rfl
  have hsecond : (∑ z ∈ surfaceCubes .d2 q O, (R ^ 2 * stripSum ς ζ R kc P' J (cube q z) g +
        coldPrice r K q θ b z)) ≤ secondCharge p l q kc K ς ζ θ c b P' O J g := by
    have h := sum_coldCharge (tA := tA) (sh := sh) (c := c) (b := b) (w := w) (s := (q : ℝ) / R)
      (surfaceCubes .d2 q O) (fun z => R ^ 2 * stripSum ς ζ R kc P' J (cube q z) g) B' V' hw0 hs0
      hQn' hVn' (le_max_left _ _) hcA hcS
    unfold secondCharge
    simp only [hdB', hdV']
    refine le_trans (le_of_eq ?_) h
    simp only [coldPrice, hpow]
    rfl

  have add_costs {x y f g F G r t : ℝ}
      (hh : x ≤ y + f + g + r + t) (hf : f ≤ F) (hg : g ≤ G) :
      x ≤ y + (F + G + r + t) := by linarith only [hh,hf,hg]
  exact add_costs hE hfirst hsecond

end PlanarCost

end ExactHubbard.Coherent
