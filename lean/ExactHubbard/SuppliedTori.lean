-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- version 1.10. The input for a general planar coefficient is isolated and discharged at 0.466.
module

public import ExactHubbard.VariableTests
public import ExactHubbard.PlanarRegions
public import ExactHubbard.PlanarSurface
public import ExactHubbard.SuppliedCubic
public import ExactHubbard.TorusAverage
public import ExactHubbard.TorusStrips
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
open MeasureTheory CellSurface GlueAverage GluePrice
open SquareTJ SquareTJ.Statements2D SquareTJ.NoReadLaw2D SquareTJ.PlanarZ
open SquareTJ.ReductionStep1_2D
open Join Restore
variable {C₀ C₁ Cw C₂ cT c₀ cp b w ς ζ R e τ η : ℝ} {q : ℕ}


theorem torus_strips_at {c₀ : ℝ} (hc : 0 < c₀) (hc' : c₀ ≤ 1/100) :
    TorusStrips alphaMin2D c₀ := by
  have hα : alphaMin2D < 1/(Real.pi-1) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi - 1)]
    unfold alphaMin2D
    linarith only [Real.pi_lt_d4]
  exact torus_strips hα hc hc'
    (Crude55.prop_5_5_physical_of_grad_singlets_and_theorem_3_1 CrudeGrad.gradient
      CrudeSinglet.singletBound square_gain)

set_option maxHeartbeats 6800000 in
/-- The full mixed-state charges of the planar comparison for the
measurement parameters used in the proof, on aligned tori. Both the
first state and the supplied near-minimizer are arbitrary ensembles. -/
theorem supplied_tori_of_gain {α : ℝ} (hα : α < 1/(Real.pi-1)) (hgain : PositiveGain α)
    (hC₀ : 0 < C₀) (hC₂ : 0 ≤ C₂) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1/100) :
    ∃ C₁ : ℝ, 24 ≤ C₁ ∧ ∀ w : ℝ, C₁ ≤ w →
    ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
    ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∃ (Cw : ℝ) (N : ℕ) (ε₀ : ℝ),
      1000*w ≤ Cw ∧ 1 ≤ N ∧ 0 < ε₀ ∧
    ∀ S : ℝ, Cw ≤ S → ∀ n : ℕ, N ≤ n → ∀ τ : ℝ, 0 < τ →
    ∀ᶠ U : ℝ in atTop,
    let R := polaronR .d2 U
    let l := smallCellSide2D R
    let l₁ := largeCellSide2D R c₀ w
    ∀ ε ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction .d2, Z.Bounds U C₀ ε →
    ∀ P : Contacts Z U b, ∀ (q : ℕ) (hq : 2 ≤ q), (q:ℝ)/R ∈ Set.Icc Cw S →
    ∀ (W : Window), W.n = n → W.α = α → W.δ = 1/16 →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → CorrectPeriod R ρ L →
      Eq31Pointwise (1/10) R n W.s L →
    ∀ K : Cells .d2 L R w, K.k ∣ q → K.offset = 0 →
    ∀ p p₁ : ℕ, ∀ [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ O : Region .d2 L, UnionGrid (d := .d2) q O →
    let π := Exterior.law hq p l O
    SurfaceLaw .d2 R w 10 q O π →
    ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
    ∀ v : V .d2 L → ℝ, (∀ x, v x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ pL ξ : ℝ, Lowest Z U P.a₀ P.m L pL → ξ ∈ Set.Icc (0:ℝ) 1 →
    ∀ X Y : Ensemble .d2 L,
    Y.energy Z U P.a₀ P.m Finset.univ 0 ≤ (-pL+ξ)*volume .d2 U L →
    ∃ (k j : ℕ) (Ψ : Recorded .d2 L k) (Φ : Recorded .d2 L j),
      X.RecordedBy Ψ ∧ Y.RecordedBy Φ ∧
      -pL * π.mean (vol .d2 R) - ξ * volume .d2 U L -
        price p p₁ l l₁ q W K O τ η C₁ Cw C₂ g Ψ Φ ≤
        π.mean (denseRhs X Z U P.a₀ P.m ε (272*Dim.d2.toNat) v) := by
  obtain ⟨B,hB,hload⟩ := physical_load .d2 C₀
  obtain ⟨_,_,hstate⟩ := high_states .d2 hC₀
  obtain ⟨e',he',hrg⟩ := Leaf.regime .d2 hC₀ hb one_pos
  obtain ⟨ς,C,hς,hς4,hC,hstrip⟩ := torus_strips hα hc₀ hc₁
    (Crude55.prop_5_5_physical_of_grad_singlets_and_theorem_3_1 CrudeGrad.gradient
      CrudeSinglet.singletBound hgain)
  obtain ⟨E,hE,hlabel⟩ := labelEstimate
  obtain ⟨a,c,w₀,ha,hc,hw₀,hav⟩ := torus_average (torus_local (C₀ := C₀) local_prices strip_prices
    hc₀ hc₁) ς hς hς4
  let C₁ := max w₀ (max (firstArea a c C C₂ + refArea c C B + fringe) (max (c*E) (refEmpty c E)))
  have h₁ : w₀ ≤ C₁ ∧ firstArea a c C C₂ + refArea c C B + fringe ≤ C₁ ∧
      c*E ≤ C₁ ∧ refEmpty c E ≤ C₁ := by
    simp only [← max_le_iff]; exact le_rfl
  refine ⟨C₁,hw₀.trans h₁.1,?_⟩
  intro w hw
  have hw' := h₁.1.trans hw
  have hw24 := hw₀.trans hw'
  have hw0 : 0 < w := by linarith only [hw24]
  let ζ := c₀/w
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz1 : ζ ≤ 1 := (div_le_self hc₀.le
    (by linarith only [hw24] : 1 ≤ w)).trans (by linarith only [hc₁])
  have hρ : 0 < ς*ζ := mul_pos hς hz
  have hρ' : ς*ζ ≤ 1/2 := (mul_le_of_le_one_right hς.le hz1).trans (by linarith only [hς4])
  obtain ⟨θ,r,σ,hθ,hθ',hr,hσ,havg⟩ := hav w hw'
  obtain ⟨η₀,hη₀,hlabels⟩ := hlabel w hw24 θ hθ hθ'
  refine ⟨ς*ζ,η₀,⟨hρ,hρ'⟩,hη₀,?_⟩
  intro η hη
  obtain ⟨F,G,hF,hG,hlabel'⟩ := hlabels η hη.1 hη.2
  let Cw := max (1000*w) (max ζ⁻¹ (max (firstHigh a c r C w c₀ F G)
    (max (refBad r c F G) (c*(C/ζ)))))
  have hwc : 1000*w ≤ Cw ∧ ζ⁻¹ ≤ Cw ∧ firstHigh a c r C w c₀ F G ≤ Cw ∧
      refBad r c F G ≤ Cw ∧ c*(C/ζ) ≤ Cw := by
    simp only [← max_le_iff]; exact le_rfl
  have hprice : Rates C₁ Cw a c r B C C₂ w c₀ ζ E F G :=
    ⟨h₁.2.1,h₁.2.2.1,h₁.2.2.2,hwc.2.2.1,hwc.2.2.2.1,hwc.2.2.2.2⟩
  have hcw : 0 < Cw := lt_of_lt_of_le (by positivity) hwc.1

  let T := 75*B + excessFactor C₂
  have hT : 0 < T := by
    have := CrudeApply.occC_pos .d2
    unfold T excessFactor
    positivity
  let δ := (1/w)/(Cw*T)
  have hd : 0 < δ := by unfold δ; positivity
  have hfee : Cw*δ*T ≤ 1/w := by unfold δ; apply le_of_eq; field_simp
  have hM : 0 < shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  obtain ⟨ε₀,hε₀,hst⟩ := hstate hb hσ one_pos hM
  obtain ⟨N,hN,htest⟩ := tests_of_gain hgain hd
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ζ^6)
  refine ⟨Cw,max N j,min ε₀ e',hwc.1,hN.trans (le_max_left _ _),lt_min hε₀ he',?_⟩
  intro S hS n hn τ ht
  have hn' := (le_max_left N j).trans hn
  have hn1 := hN.trans hn'
  have hn6 : 1 ≤ ζ^6*n := (div_le_iff₀' (by positivity : 0 < ζ^6)).mp
    (hj.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hR := Layout.radii .d2
  filter_upwards [hst,hrg,hload,hR.eventually htest,hR.eventually (havg S (hcw.trans_le hS)),
    hR.eventually (hstrip w hw24 n hn1 hn6 S (hwc.1.trans hS)),
    hR.eventually (cellSides_rpow_eventually hc₀ hw0),
    hR.eventually_ge_atTop (1/(ς*ζ)),hR.eventually_ge_atTop 2,hR.eventually_ge_atTop (CrudeApply.occR .d2),
    hR.eventually_ge_atTop (2*walls .d2 C₀*w)] with U hstU hrgU hloadU htestU havU hstripU hsize hrho hr2 hro hwall
  intro R l l₁ ε hε Z hZ P q hq hqS W hWn hWα hWδ
  have hRU : 1 ≤ R := le_trans (by norm_num) hr2
  have hr0 := zero_lt_one.trans_le hRU
  have h1000 := hwc.1.trans hqS.1
  have hq1 : 1 ≤ (q:ℝ)/R := by linarith only [hw24,h1000]
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr0).mp hq1
  have hsmall : Fits R l := ⟨hsize.1,hsize.2.1⟩
  have hlarge : Fits R l₁ := hsize.2.2
  obtain ⟨kc,hkc,hkc'⟩ := exists_nat_pow_near (show 1 ≤ ς*ζ*R from (div_le_iff₀' hρ).mp hrho) (by norm_num : (1:ℝ) < 2)
  have hlo : ς*ζ*R/2 ≤ ((2^kc:ℕ):ℝ) := by push_cast; rw [pow_succ] at hkc'; linarith
  have hhi : ((2^kc:ℕ):ℝ) ≤ ς*ζ*R := by push_cast; exact hkc
  obtain ⟨y,hy,hchoice⟩ := hstU.2 ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ Z hZ P 1 one_pos
  have hp0 := (hrgU ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ Z hZ P).pressure.1
  have hstrip' := hstripU W.s q kc hq h1000
    (hwc.2.1.trans hqS.1) hqS.2 hlo hhi W hWn rfl hWα hWδ
  filter_upwards [hchoice,hstrip',havU q kc hq h1000 hqS.2 hlo hhi,
      eventually_ge_atTop (14*q),eventually_gt_atTop (100*l+6),eventually_gt_atTop (100*l₁+6),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)]
    with L hA hstripL havL h14 hbig hbig' hLR
  intro _ htL hqL hper heq K hk hk0 p p₁ _ _ hp hp₁ O hO π hπ g hg v hv pL ξ hmin hξ X Y hy'
  obtain ⟨k',ha',hb',hd'⟩ := hper
  have hdiv : 2^kc ∣ L := (pow_dvd_pow 2 (show kc ≤ k'+1 from le_of_not_gt fun hg =>
    (not_le.mpr hb') ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hg.le).trans hkc))).trans hd'
  obtain ⟨A⟩ := hA htL
  have hp' := unique_pressure hstU.1 hmin A.lowest
  subst pL
  have hbase : -1 ≤ A.p := by linarith only [hp0,(abs_le.mp A.approx).1,hy.2]
  obtain ⟨k,Ψ,hΨ⟩ := Leaf.recorded_exists X
  obtain ⟨i,Φ,hΦ⟩ := Leaf.recorded_exists Y
  refine ⟨k,i,Ψ,Φ,hΨ,hΦ,?_⟩
  have hld := hloadU A.allowed htL hLR A.bulk A.lowest hbase hξ.2 hΦ hg hy'
  have hl := fits_bounds hRU hsmall heq.lower heq.upper
  have hl₁ := fits_bounds hRU hlarge heq.lower heq.upper
  have hx := htestU n W.s l₁ q hn' hl₁.1 (by omega) hlarge.1 hlarge.2 hRq W hWn
    rfl hWα hWδ L htL heq p₁ hp₁
  obtain ⟨S',hS',hO'⟩ := hO
  exact two_regions A.allowed A.lowest A.large A.bulk rfl htL hg
    (fun t => permute_valid (FixedU.Spin.shiftO (d := .d2) t)) A.slope A.sea hp (by omega)
    hp₁ (by omega) hk hk0 hd.le hcw.le hfee hx hq hqL (by omega) hw24 hr2 hro h1000
    hl.2.2.1 hwall hc₀ (by linarith only [hc₁]) rfl ha (zero_le_one.trans hc)
    hr hC.le hB.le hE hF hG hC₂ (havL htL hqL hdiv) (hstripL htL hqL hdiv heq p p₁ hp hp₁)
    (hlabel' hq ht hr2 hl.2.2.1 h1000 (by omega) hqL hp K hk hk0) hprice S' hS' hO'
    hπ v hv hΨ hΦ hξ hy' hld

/-- The unconditional endpoint case. -/
theorem supplied_tori (hC₀ : 0 < C₀) (hC₂ : 0 ≤ C₂) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1/100) :
    ∃ C₁ : ℝ, 24 ≤ C₁ ∧ ∀ w : ℝ, C₁ ≤ w →
    ∃ ρ η₀ : ℝ, ρ ∈ Set.Ioc (0:ℝ) (1/2) ∧ 0 < η₀ ∧
    ∀ η ∈ Set.Ioc (0:ℝ) η₀, ∃ (Cw : ℝ) (N : ℕ) (ε₀ : ℝ),
      1000*w ≤ Cw ∧ 1 ≤ N ∧ 0 < ε₀ ∧
    ∀ S : ℝ, Cw ≤ S → ∀ n : ℕ, N ≤ n → ∀ τ : ℝ, 0 < τ →
    ∀ᶠ U : ℝ in atTop,
    let R := polaronR .d2 U
    let l := smallCellSide2D R
    let l₁ := largeCellSide2D R c₀ w
    ∀ ε ∈ Set.Icc (0:ℝ) ε₀, ∀ Z : Interaction .d2, Z.Bounds U C₀ ε →
    ∀ P : Contacts Z U b, ∀ (q : ℕ) (hq : 2 ≤ q), (q:ℝ)/R ∈ Set.Icc Cw S →
    ∀ (W : Window), W.n = n → W.α = alphaMin2D → W.δ = 1/16 →
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → q ∣ L → CorrectPeriod R ρ L →
      Eq31Pointwise (1/10) R n W.s L →
    ∀ K : Cells .d2 L R w, K.k ∣ q → K.offset = 0 →
    ∀ p p₁ : ℕ, ∀ [NeZero p] [NeZero p₁], CellParams L p l → CellParams L p₁ l₁ →
    ∀ O : Region .d2 L, UnionGrid (d := .d2) q O →
    let π := Exterior.law hq p l O
    SurfaceLaw .d2 R w 10 q O π →
    ∀ g : TJConf (V .d2 L) → ℝ, IsLocalGauge (torusGraph 2 L) g →
    ∀ v : V .d2 L → ℝ, (∀ x, v x ∈ Set.Icc (0:ℝ) (U/4)) →
    ∀ pL ξ : ℝ, Lowest Z U P.a₀ P.m L pL → ξ ∈ Set.Icc (0:ℝ) 1 →
    ∀ X Y : Ensemble .d2 L,
    Y.energy Z U P.a₀ P.m Finset.univ 0 ≤ (-pL+ξ)*volume .d2 U L →
    ∃ (k j : ℕ) (Ψ : Recorded .d2 L k) (Φ : Recorded .d2 L j),
      X.RecordedBy Ψ ∧ Y.RecordedBy Φ ∧
      -pL * π.mean (vol .d2 R) - ξ * volume .d2 U L -
        price p p₁ l l₁ q W K O τ η C₁ Cw C₂ g Ψ Φ ≤
        π.mean (denseRhs X Z U P.a₀ P.m ε (272*Dim.d2.toNat) v) := by
  have hα : alphaMin2D < 1/(Real.pi-1) := by
    rw [lt_div_iff₀ (by linarith [Real.pi_gt_three] : 0 < Real.pi - 1)]
    unfold alphaMin2D
    linarith only [Real.pi_lt_d4]
  exact supplied_tori_of_gain hα square_gain hC₀ hC₂ hb hc₀ hc₁

end PlanarCost

end ExactHubbard.Coherent
