-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarWindows
public import ExactHubbard.PlanarLengths
public import ExactHubbard.ChainParameters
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

set_option maxHeartbeats 5700000 in
theorem surface_schedule (hC₀ : 0 < C₀) (hC₂ : 0 ≤ C₂) :
    SurfaceSchedule C₀ C₂ := by
  obtain ⟨B,hB,hstate⟩ := high_states .d2 hC₀
  obtain ⟨ς,C,hς,hς4,hC,hstrip⟩ := two_strips
  obtain ⟨E,hE,hlabel⟩ := labelEstimate
  obtain ⟨a,c,w₀,ha,hc,hw₀,hav⟩ := physical_average (C₀ := C₀)
    (by norm_num : (0:ℝ) < 1/100) le_rfl ς hς hς4
  let C₁ := max w₀ (max (firstArea a c C C₂ + refArea c C B + fringe) (max (c*E) (refEmpty c E)))
  have h₁ : w₀ ≤ C₁ ∧ firstArea a c C C₂ + refArea c C B + fringe ≤ C₁ ∧
      c*E ≤ C₁ ∧ refEmpty c E ≤ C₁ := by
    simp only [← max_le_iff]; exact le_rfl
  refine ⟨C₁,hw₀.trans h₁.1,?_⟩
  intro b hb w hw
  have hb0 := hb.1
  have hw' := h₁.1.trans hw
  have hw24 := hw₀.trans hw'
  have hw0 : 0 < w := by linarith only [hw24]
  let ζ := (1/100)/w
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz1 : ζ ≤ 1 := (div_le_self (by norm_num : (0:ℝ) ≤ 1/100)
    (by linarith only [hw24] : 1 ≤ w)).trans (by norm_num)
  have hρ : 0 < ς*ζ := mul_pos hς hz
  have hρ' : ς*ζ ≤ 1/2 := (mul_le_of_le_one_right hς.le hz1).trans (by linarith only [hς4])
  obtain ⟨θ,r,σ,hθ,hθ',hr,hσ,havg⟩ := hav w hw'
  obtain ⟨η₀,hη₀,hlabels⟩ := hlabel w hw24 θ hθ hθ'
  have hρs := Sec1.rhoStarConst_pos .d2
  refine ⟨ς*ζ,min η₀ (b*rhoStarConst .d2/2),⟨hρ,hρ'⟩,by positivity,?_⟩
  intro η hη
  have hη2 : 2*η ≤ b*rhoStarConst .d2 := by linarith only [hη.2.trans (min_le_right _ _)]
  obtain ⟨F,G,hF,hG,hlabel'⟩ := hlabels η hη.1 (hη.2.trans (min_le_left _ _))
  let Cw := max (1000*w) (max ζ⁻¹ (max (firstHigh a c r C w (1/100) F G)
    (max (refBad r c F G) (c*(C/ζ)))))
  have hwc : 1000*w ≤ Cw ∧ ζ⁻¹ ≤ Cw ∧ firstHigh a c r C w (1/100) F G ≤ Cw ∧
      refBad r c F G ≤ Cw ∧ c*(C/ζ) ≤ Cw := by
    simp only [← max_le_iff]; exact le_rfl
  have hprice : Rates C₁ Cw a c r B C C₂ w (1/100) ζ E F G :=
    ⟨h₁.2.1,h₁.2.2.1,h₁.2.2.2,hwc.2.2.1,hwc.2.2.2.1,hwc.2.2.2.2⟩
  have hcw : 0 < Cw := lt_of_lt_of_le (by positivity) hwc.1
  let v := min (b*rhoStarConst .d2) ((1/w)/(2*Cw))
  have hv : 0 < v := by unfold v; positivity
  have hvb : v ≤ b*rhoStarConst .d2 := min_le_left _ _
  have hfee : 2*Cw*v ≤ 1/w := (le_div_iff₀' (by positivity : 0 < 2*Cw)).mp (min_le_right _ _)
  refine ⟨Cw,hwc.1,?_⟩
  intro cT c₀ hT hc₀
  obtain ⟨e,he,he1,he2⟩ := ref_small hv hB hT hc₀
  have he0 := he.1
  have hM : 0 < shellLimit .d2 w := by
    have := shellCoeff_pos .d2
    unfold shellLimit
    positivity
  obtain ⟨ε₀,hε₀,hst⟩ := hstate hb hσ he0 hM
  obtain ⟨N,hN,htest⟩ := test_schedule he0
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ζ^6)
  let S₀ := max Cw (352/e)
  let τ₀ := (e/4)/step1ExConst2D
  have hτ₀ : 0 < τ₀ := div_pos (by positivity) step1ExConst2D_pos
  refine ⟨e,S₀,max N j,τ₀,ε₀,he,le_max_left _ _,hN.trans (le_max_left _ _),hτ₀,hε₀,?_⟩
  intro S hS n hn τ ht ht'
  have hτ := (le_div_iff₀' step1ExConst2D_pos).mp ht'
  have hn' := (le_max_left N j).trans hn
  have hn1 := hN.trans hn'
  have hn6 : 1 ≤ ζ^6*n := (div_le_iff₀' (by positivity : 0 < ζ^6)).mp
    (hj.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  have hsw : 1000*w ≤ S₀ := hwc.1.trans (le_max_left _ _)
  have hS0 : 0 < S := hcw.trans_le ((le_max_left _ _).trans hS)
  have hR := Layout.radii .d2
  have hR' := hR.eventually (rates_eventually (F := cT*c₀ * lossCoeff w η) he0 ht hτ)
  filter_upwards [hst,hR',hR.eventually htest,hR.eventually (havg S hS0),
    hR.eventually (hstrip w hw24 n hn1 hn6 S (hsw.trans hS)),
    hR.eventually (cellSides_rpow_eventually (by norm_num : (0:ℝ) < 1/100) hw0),
    hR.eventually_ge_atTop 2,hR.eventually_ge_atTop (CrudeApply.occR .d2),
    hR.eventually_ge_atTop (2*walls .d2 C₀*w)] with U hstU hrs htestU havU hstripU hsize hr2 hro hwall
  intro R l l₁ ε hε Z hZ P q hq hper hqS hgeo W hWn hWα hWδ hstop hs1 hs2 μ hμ x hx
  have hRU : 1 ≤ R := le_trans (by norm_num) hr2
  have hr0 := zero_lt_one.trans_le hRU
  have h1000 := hsw.trans hqS.1
  have hq1 : 1 ≤ (q:ℝ)/R := by linarith only [hw24,h1000]
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr0).mp hq1
  have hscale : 352 / ((q:ℝ)/R)^2 ≤ e := by
    have hq2 : (q:ℝ)/R ≤ ((q:ℝ)/R)^2 := by nlinarith only [hq1]
    rw [div_le_iff₀ (by positivity : 0 < ((q:ℝ)/R)^2)]
    exact (div_le_iff₀' he0).mp ((le_max_right _ _).trans (hqS.1.trans hq2))
  have hμ' : |R^2*μ| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hμ,Sec1.kappaConst_pos .d2,he.2]
  have hsmall : Fits R l := ⟨hsize.1,hsize.2.1⟩
  have hlarge : Fits R l₁ := hsize.2.2
  have hl := fits_bounds hRU hsmall hs1 hs2
  obtain ⟨kc,hlo,hhi,hdiv⟩ := dyadic (ς := ς) (ζ := ζ) hper
  obtain ⟨y,hy,hchoice⟩ := hstU.2 ε hε Z hZ P _ (half_pos hx)
  have hstrip' := hstripU W.s q kc hq h1000
    (hwc.2.1.trans ((le_max_left _ _).trans hqS.1)) hqS.2 hlo hhi hdiv W hWn rfl hWα hWδ
  filter_upwards [hchoice,hstrip',havU q kc hq h1000 hqS.2 hlo hhi hdiv,
      hrs l q W hsmall hRq hs1 hs2 μ hμ',hrs l₁ q W hlarge hRq hs1 hs2 μ hμ',
      eventually_ge_atTop (14*q),eventually_gt_atTop (100*l+6),eventually_gt_atTop (100*l₁+6),
      eventually_ge_atTop (2^(n+3)*W.s)] with L hA hstripL havL hrate hrates h14 hbig hbig' heq31
  intro _ htL D K hk hk0 p p₁ _ _ hp hp₁ ξ cp T hξ hcb
  obtain ⟨A⟩ := hA htL
  have eq31 : Eq31Pointwise (1/10) R n W.s L := ⟨hn1,hl.2.1,hs1,hs2,heq31⟩
  have H : RefSetup D W K (kappaConst .d2) μ τ η cT c₀ (e/2) e e ξ (2*B) v :=
    ⟨htL,h14,hk,hk0,hRU,by linarith only [hw24],hη.1,ht,hq1,hscale,
      by rw [hWα]; norm_num [alphaMin2D],by rw [hWα]; norm_num [alphaMin2D],hstop,
      hT,hc₀,by positivity,he,hμ,hξ,⟨half_pos he0,half_le_self he0.le⟩,⟨he0.le,le_rfl⟩,he1,he2⟩
  have Ms : RefMesh L p l q W R μ τ w η cT c₀ (e/2) e e :=
    ⟨hp,by have := hgeo.fine_small; omega,hbig,hrate.1,hrate.2.1,hrate.2.2,
      htestU n W.s l q hn' hgeo.pos_small (by omega) hsmall.1 hsmall.2 hRq W hWn rfl hWα hWδ
        L htL eq31 p hp⟩
  have Ml : RefMesh L p₁ l₁ q W R μ τ w η cT c₀ (e/2) e e :=
    ⟨hp₁,by have := hgeo.fine_large; omega,hbig',hrates.1,hrates.2.1,hrates.2.2,
      htestU n W.s l₁ q hn' hgeo.pos_large (by omega) hlarge.1 hlarge.2 hRq W hWn rfl hWα hWδ
        L htL eq31 p₁ hp₁⟩
  unfold Comparison
  intro _ g u hg hu
  exact planar_comparison A hq H Ms Ml hcb hb0 hv.le hvb hη2 hfee hy.2 hw24 hr2 hro h1000
    hl.2.2.1 hwall rfl ha (zero_le_one.trans hc) hr hC.le hB.le hE hF hG hC₂ hprice
    (havL htL D.divides) (hstripL htL D.divides eq31 p p₁ hp hp₁)
    (hlabel' hq ht hr2 hl.2.2.1 h1000 (by omega) D.divides hp K hk hk0) hg hu

end PlanarCost

end ExactHubbard.Coherent
