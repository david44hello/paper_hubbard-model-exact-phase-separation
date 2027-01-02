-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarWidth
public import ExactHubbard.PlanarVanishing
public import ExactHubbard.PlanarDecay
public import ExactHubbard.PlanarSurface
public import SquareTJ.CollarGridPrice2D
public import SquareTJ.Assembly2D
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
open WeakExchange.Exterior (root)
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable {U b c S ρ w δ τ η R a : ℝ}

open SquareTJ.Assembly2D

set_option maxHeartbeats 6500000 in
theorem planar_fixed : FixedRadius .d2 := by
  intro C₀ hc₀
  have hα : 1 - thetaVal .d2 ≤ alphaMin2D := by norm_num [thetaVal,alphaMin2D]
  have hα1 : alphaMin2D ≤ 1 := by norm_num [alphaMin2D]
  have hα0 : 0 < alphaMin2D := by norm_num [alphaMin2D]
  obtain ⟨H,cT,b₀,cp,_,hcT,hb₀,hb₈,hcp,s,hs,hbud⟩ := torus_cube_budgets .d2
  obtain ⟨Ho,hHo,hind⟩ := SquareTJ.Collar2D.TruncatedPair.grid_replacement alphaMin2D
  obtain ⟨B,D,B',D',C,Rm,hB,hD,hB',hD',hC,hRm,hgain⟩ := planar_mesh
  let H₀ := max Ho ((3:ℝ)^Dim.d2.toNat * H)
  obtain ⟨C₂,hC₂,hbr⟩ := planar_bracket (C₂₀ := H₀) (hHo.trans (le_max_left _ _))
  have hthr : (3:ℝ)^Dim.d2.toNat*H ≤ C₂ := (le_max_right _ _).trans hC₂
  have h₂ : 1 ≤ C₂ := hHo.trans ((le_max_left _ _).trans hC₂)
  obtain ⟨C₁,h₁,hwidth⟩ := hind C₂ ((le_max_left _ _).trans hC₂)
  obtain ⟨A,hA,hcmp⟩ := surface_schedule hc₀ (zero_le_one.trans h₂)
  let c := gainConstant cT cp
  have hc : 0 < c := by unfold c gainConstant; positivity
  obtain ⟨b₁,hb₁,hwant⟩ := planar_b_small (planarLeading B B' C₁ A) hc
  refine ⟨min b₁ (min b₀ (1/16)),c,by positivity,hc,?_⟩
  intro b hb
  have hb' := hb.1
  obtain ⟨hb₁',hbb,hb16⟩ := (show b ≤ b₁ ∧ b ≤ b₀ ∧ b ≤ 1/16 by
    simpa only [le_min_iff] using hb.2)
  have hb8 : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb',hbb.trans hb₈⟩
  let w := max A (max C₁ (1/b))
  have hw : 24 ≤ w := hA.trans (le_max_left _ _)
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw0 := zero_lt_one.trans_le hw1
  have hlead := hwant b ⟨hb',hb₁'⟩ w ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ρg,ηg,hρg,hηg,hgt⟩ := hcmp b ⟨hb',hb16⟩ w (le_max_left _ _)
  obtain ⟨ρ,ηo,hρ,hρ',hηo,hot⟩ := hwidth w ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨ηT,hηT,hbt⟩ := hbud b hb' hbb
  let η := min (min ηT ηg) (min ηo (b/2))
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := by linarith only [show η ≤ b/2 from
    (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨c₀,S₀,hc₀',_,hbt'⟩ := hbt η w hη ((min_le_left _ _).trans (min_le_left _ _)) hw1
  obtain ⟨Cg,hcg,hgc⟩ := hgt η ⟨hη,(min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨e,Sg,Ng,τg,eg,he,hSg,hNg,hτg,heg,hcomp⟩ := hgc cT c₀ hcT hc₀'
  obtain ⟨Cw,hcw,hoc⟩ := hot η hη ((min_le_right _ _).trans (min_le_left _ _))
  have hwc : 0 ≤ Cw := le_trans (by positivity) hcw
  let k₀ := max 1 (planarTail D D' C₁ Cw A Cg)
  let γ := earningRate cT c₀
  have hγ : 0 < γ := earning_pos hcT hc₀'
  refine ⟨k₀,γ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hγ,?_⟩
  intro M hM
  refine ⟨max ρ ρg,⟨lt_max_of_lt_left hρ,max_le hρ' hρg.2⟩,?_⟩
  intro c₅ _
  let a := interface .d2 b 1 c
  have ha : 0 < a := planar_interface_positive hb' hc one_pos
  have hρ₀ := Sec1.rhoStarConst_pos .d2
  have hL := label_penalty_pos hb'
  let δ₁ := min b (1/(220*labelPenalty b))
  have hd₁ : 0 < δ₁ := by unfold δ₁; positivity
  have hd₁' : 220*labelPenalty b*δ₁ ≤ 1 :=
    (le_div_iff₀' (by positivity : 0 < 220*labelPenalty b)).mp (min_le_right _ _)
  have hcf : 0 < collarFactor .d2 M := by
    have hm : 0 < M := by omega
    unfold collarFactor; positivity
  let δ₂ := a / (γ*collarFactor .d2 M)
  have hd₂ : 0 < δ₂ := by unfold δ₂; positivity
  have hd₂' : γ*δ₂*collarFactor .d2 M ≤ a := by unfold δ₂; field_simp; exact le_rfl
  filter_upwards [eventually_ge_atTop S₀,eventually_ge_atTop Sg,eventually_ge_atTop Cw,
    eventually_ge_atTop (166500*cT*cp*planeHotFactor C C₂),
    eventually_ge_atTop (4*wallFlat*activeFactor .d2 M/a)] with S hs₀ hsg hsw hshot hswall
  have hs1 : 1 ≤ S := by linarith only [hcg,hSg,hsg,hw]
  have hwall := (div_le_iff₀' ha).mp hswall
  let V := 4 * wallSlope * activeFactor .d2 M
  have hV : 0 < V := by have := wallSlope_pos; unfold V activeFactor; positivity
  let δ := min (1/2) (a/(V*(S+1)))
  have hspos := zero_lt_one.trans_le hs1
  have hd : 0 < δ := by unfold δ; positivity
  have hdhalf : δ ≤ 1/2 := min_le_left _ _
  have hdV : V*δ*(S+1) ≤ a := by
    rw [mul_right_comm,← le_div_iff₀' (by positivity : 0 < V*(S+1))]
    exact min_le_right _ _
  let τ := min τg δ
  have hτ : 0 < τ := lt_min hτg hd
  obtain ⟨Nt,hNt,htest⟩ := test_schedule (by positivity : 0 < δ/100)
  let n := max Ng Nt
  have hn : 1 ≤ n := hNg.trans (le_max_left _ _)
  obtain ⟨Ro,hRo,hrep⟩ := hoc (S+1) (by linarith) (δ/4) (by positivity)
  obtain ⟨hslow,hs_top,hstop,hpow,hμ,_⟩ := hs n hn
  let μ := fun R => Balanced.balancedMu .d2 R n (s n R)
  have hRo0 := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  let t := min e (δ/200)
  have ht : 0 < t := lt_min he.1 (by positivity)
  have htd : t ≤ δ/200 := min_le_right _ _
  have hge := hcomp (S+1) (by linarith only [hsg]) n (le_max_left _ _) τ hτ (min_le_left _ _)
  have htst : 0 < 1/(728^3/(δ/100)^2+728) := by positivity
  have hR := radii .d2
  have h₀ : 0 < (1:ℝ)/100 := by norm_num
  have hv := planar_trace_small (τ := τ) (S := S+1) hd₁ hd₂
    (by linarith only [h₂] : 0 < C₂+1) hw0 hη
  have hdec := eventual_losses hd hτ (min_le_right _ _) (by linarith only [hs1] : 1 ≤ S+1)
  refine ⟨t,eg,ht,heg,?_⟩
  filter_upwards [hbr,hge,hR.eventually_ge_atTop Rm,hR.eventually_ge_atTop Ro,hR.eventually hsen,
    hR.eventually (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0))),
    hR.eventually (hstop.eventually (gt_mem_nhds htst)),hR.eventually (hbt' n hn),
    hR.eventually (hslow.2 (1/10) (by norm_num)),
    hR.eventually (aligned_eventually_2D hw0 hρ (S+1)),
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2*(S+1))),
    hR.eventually (Metric.tendsto_nhds.mp hμ _ ht),
    hR.eventually htest,hR.eventually hdec,hR.eventually hv,
    hR.eventually (cellSides_rpow_eventually h₀ hw0),
    hR.eventually_ge_atTop 1600,hR.eventually_ge_atTop (1600*w/(1/100)),
    hR.eventually_ge_atTop (1/ρ),hR.eventually_ge_atTop (1/ρg),
    hR.eventually_ge_atTop (2*(1584*collarFactor .d2 (M-1))/a),
    eventually_ge_atTop (128*a/rhoStarConst .d2),
    eventually_ge_atTop (32*cT*cp*labelPenalty b/rhoStarConst .d2)]
    with U hbrU hgeoU hrm hro hlen hstopR hstopT hbudget hslowR hK hroot hmu
      htestU hdecU hvU hsize hr16 hlarge hp₁ hp₂ hface hmass hdbl
  intro ε heps Z H hreg hu k x hx
  let R := polaronR .d2 U
  let l := smallCellSide2D R
  let l₁ := largeCellSide2D R (1/100) w
  have hr : 0 < R := polaronR_pos .d2 hu
  have hr1 : 1 ≤ R := hRm.trans hrm
  have hsN : 1 ≤ s n R := by exact_mod_cast hRo.trans hlen
  let W : Window := ⟨n,s n R,hn,hsN,alphaMin2D,hα0,hα1,1/16,by norm_num,by norm_num⟩
  have hbal : balanced .d2 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d2 hr n _
  have hwstop : (W.stop:ℝ)/R ≤ 1/Ro := le_of_lt hstopR
  rw [Real.dist_eq] at hmu
  have hm : |R^2 * μ R - kappaConst .d2| < t := hmu
  have hclose : |H.m - R^2*μ R| ≤ δ/100 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hreg.slope,abs_lt.mp hm,htd]
  have hμb : |R^2 * μ R| ≤ kappaConst .d2 + 1 := by
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hm,htd,hdhalf,Sec1.kappaConst_pos .d2]
  have hμg : |kappaConst .d2 - R^2*μ R| ≤ e := by
    rw [abs_sub_comm]; exact hm.le.trans (min_le_left _ _)
  let y := x/6
  let ξ₀ := min e y
  let ξ := y+y-ξ₀
  have hy : 0 < y := by unfold y; positivity
  have hξ₀ : 0 < ξ₀ := lt_min he.1 hy
  have hξ : 0 < ξ := sub_pos.mpr ((min_le_right _ _).trans_lt (by linarith only [hy]))
  have hξeq : ξ₀+ξ = y+y := by unfold ξ; ring
  have hsmall : PlanarCost.Fits R l := ⟨hsize.1,hsize.2.1⟩
  have hbig : PlanarCost.Fits R l₁ := hsize.2.2
  have hl := (fits_bounds hr1 hsmall hslowR.1 hslowR.2).2.2.1
  have hl₁ := (fits_bounds hr1 hbig hslowR.1 hslowR.2).2.2.1
  refine planar_all_sides (M := M) (k := k) (S := S) (ρ := max ρ ρg) hu
    (fun L _ G => G.AtRadius H ε c c₅ x (priceTarget .d2 b c) k₀ γ hu) ?_
  intro q hq hp
  have h1000 := (hcg.trans (hSg.trans hsg)).trans hq.1
  have hp' := hp.mono hr.le (le_max_left _ _) ((div_le_iff₀' hρ).mp hp₁)
  have hpg := hp.mono hr.le (le_max_right _ _) ((div_le_iff₀' hρg.1).mp hp₂)
  have hslo : 1 ≤ (q:ℝ)/R := hs1.trans hq.1
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr).mp hslo
  have hr2 : 2 ≤ root R := by linarith only [hroot,hs1]
  have hg := noread_geometry_2D h₀ hr16 hlarge hw1 hr2 hroot h1000 hq.2
  have hq2 : 2 ≤ q := by have := hg.fine_small; have := hg.pos_small; omega
  have hst : W.stop ≤ q := by
    have hstop' := hwstop.trans (one_div_le_one_div_of_le zero_lt_one hRo)
    rw [div_one] at hstop'
    exact_mod_cast ((div_le_iff₀ hr).mp hstop').trans (by simpa using hRq : 1*R ≤ (q:ℝ))
  obtain ⟨hthin,hthin',htrunc,hchem⟩ := hdecU q l l₁ W hsmall hbig hRq hq.2 hslowR.1 hslowR.2
  obtain ⟨htrace,htrace'⟩ := hvU l l₁ q W.s hsmall hbig hslowR.1 hslowR.2 hq.2
  have hcompare := hgeoU ε heps Z hreg.bounds H q hq2 hpg ⟨hsg.trans hq.1,hq.2⟩ hg W
    rfl rfl rfl hst hslowR.1 hslowR.2 (μ R) hμg (y+y) (add_pos hy hy)
  have hcut := hrep R hro q hq2 hp' ⟨hsw.trans hq.1,hq.2⟩ W rfl rfl hlen hwstop
    (μ R) (Balanced.balancedMu_pos .d2 hr _ _) hbal ξ hξ
  filter_upwards [hbudget (μ R) W rfl rfl hα hbal q (by omega) (hs₀.trans hq.1) ξ₀ hξ₀,
    hcompare,hcut,hreg.bounds.2.2,eventually_ge_atTop (14*q),
    eventually_gt_atTop (100*l+6),eventually_gt_atTop (100*l₁+6),
    eventually_ge_atTop (2^(n+3)*W.s),tendsto_natCast_atTop_atTop.eventually_ge_atTop (8/y)]
    with L hbudL hcmpL hreplace hZ h14 hls hlg heq31 hend
  intro inst hev hdiv G heq hM'
  subst q
  obtain ⟨K,hk,hk0⟩ := hK (by linarith only [h1000,hw] : w ≤ (G.q:ℝ)/R) hq.2 hp' hdiv
  obtain ⟨p,hpC⟩ := exists_cellParams hg.pos_small (by omega : 17*l ≤ L)
  obtain ⟨p₁,hpD⟩ := exists_cellParams hg.pos_large (by omega : 17*l₁ ≤ L)
  let _ : NeZero p := ⟨Nat.ne_of_gt hpC.m_pos⟩
  let _ : NeZero p₁ := ⟨Nat.ne_of_gt hpD.m_pos⟩
  have eq31 : Eq31Pointwise (1/10) R n W.s L := ⟨hn,hsN,hslowR.1,hslowR.2,heq31⟩
  have hcond : LayerConditions L p p₁ l l₁ G.q W R w H.m (μ R) δ τ :=
    ⟨hev,hpC,hpD,hg,rfl,hRq,⟨hd,hdhalf⟩,hτ,hst,h14,hls,hlg,hclose,hμb,
      planar_stop hr hRq W hd hstopT.le,htrunc,hchem,
      htestU n W.s l G.q (le_max_right _ _) hg.pos_small (by omega) hsmall.1 hsmall.2
        hRq W rfl rfl rfl rfl L hev eq31 p hpC,
      htestU n W.s l₁ G.q (le_max_right _ _) hg.pos_large (by omega) hbig.1 hbig.2
        hRq W rfl rfl rfl rfl L hev eq31 p₁ hpD,hthin,hthin'⟩
  have hwidth' : G.scale U 0 ∈ Set.Icc S (S+1) := by rwa [G.scale_base]
  have hrates := G.planar_gains_small hu hr1 hb8 hcT hcp h₂ hC.le hd₁' (by rw [hM']; exact hd₂')
    (hs1.trans hwidth'.1) (hshot.trans hwidth'.1) ((div_le_iff₀' hρ₀).mp hdbl)
  have hbK := hbudL K G.grid hk0 C₂ hthr Unit
  have hme := hgain (c₅ := c₅) (k := k₀) G W hu hq2 K hcond hrm hw1 h1000 hl hl₁ hb8 hη hηb
    (zero_le_one.trans h₁) h₂ hwc (show 1 ≤ A by linarith only [hA])
    ((by positivity : 0 ≤ 1000*w).trans hcg) hcT hcp hc₀' (by positivity : 0 ≤ δ/4)
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hd.le)) hξ.le hξ₀.le hd₁.le
    (min_le_left _ _) hd₂.le hrates hlead (le_max_right _ _) htrace htrace'
    (hreplace hev hdiv K hk hk0 p hpC hg.fine_small) ⟨_,hbK⟩
  have hallow : PlanarAllowance G.M a R U δ (G.scale U 0) := by
    rw [G.scale_base,hM']
    exact planar_allowance ha ((div_le_iff₀' hρ₀).mp hmass) ((div_le_iff₀' ha).mp hface)
      hs1 hq hwall hd hdV
  have hend' : 8 ≤ (y+y)*(L:ℝ) := ((div_le_iff₀' hy).mp hend).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy.le) (Nat.cast_nonneg _))
  have hcmp' : PlanarCost.Comparison H ε A Cg C₂ τ η (y+y) hq2 p p₁ l l₁ W K :=
    hcmpL hev G.grid K hk hk0 p p₁ hpC hpD (min_le_left _ _) hbK
  have hbr' : G.PlanarBound H W A Cg C₂ a ε η (μ R) δ τ (2*(y+y)) hu hq2 p p₁ l l₁ K :=
    hbrU hu G hreg ha hw0 (add_pos hy hy) hend' (hZ hev)
      hcond hallow hq2 hcmp'
  rw [hξeq] at hme
  rw [show x = 3*(y+y) by unfold y; ring]
  exact G.planar_radius hu hq2 hcond (by exact hbr') hme

end ExactHubbard.Layout
