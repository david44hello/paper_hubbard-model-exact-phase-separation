-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.MeshLengths
public import WeakExchange.GridPrice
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
open WeakExchange.Exterior (root readings)
open CrudeApply (pathConst)
open HubbardCoexistence.Phys.Plaquette
variable {U b c S ρ w : ℝ}
open WeakExchange.Flex (Mesh)
open HubbardTexture (alpha0)

set_option maxHeartbeats 5000000 in
theorem cubic_fixed : FixedRadius .d3 := by
  intro C₀ hc₀
  have hα : 1 - thetaVal .d3 ≤ alpha0 := by norm_num [thetaVal,alpha0]
  have hα1 : alpha0 ≤ 1 := by norm_num [alpha0]
  have ha2 : 1/2 ≤ alpha0 := by norm_num [alpha0]
  obtain ⟨test,CII,hII,hshift⟩ := Flex.schedule_of_ratio Flex.fixed_at_ratio
  obtain ⟨H,cT,b₀,cp,_,hcT,hb₀,hb₈,hcp,s,hs,hbud⟩ := torus_cube_budgets_with .d3 test
  obtain ⟨Ho,hHo,hind⟩ := TruncatedPair.grid_replacement alpha0
  obtain ⟨B,D,B',D',C,C₃,C₄,Rm,hB,hD,hB',hD',hC,hC₃,hC₄,hRm,hgain⟩ := mesh_gain
  obtain ⟨Cref,hCref,hcmp⟩ := cubic_comparison hc₀
  obtain ⟨ς,hς,hς',hpath,hshell⟩ := mesh_aperture
  let H₀ := max Ho ((3:ℝ)^Dim.d3.toNat * H)
  obtain ⟨Cr,C₂,hCr,hC₂,hbr⟩ := cubic_bracket (C₂₀ := H₀) (hHo.trans (le_max_left _ _))
  have hthr : (3:ℝ)^Dim.d3.toNat*H ≤ C₂ := (le_max_right _ _).trans hC₂
  have h₂ : 1 ≤ C₂ := hHo.trans ((le_max_left _ _).trans hC₂)
  obtain ⟨C₁,h₁,hwidth⟩ := hind C₂ ((le_max_left _ _).trans hC₂)
  let c := gainConstant cT cp
  have hc : 0 < c := by unfold c gainConstant; positivity
  obtain ⟨b₁,hb₁,hwant⟩ := mesh_small (meshLeading B B' C₀ C₂ Cref ς C₁) hc
  refine ⟨min b₁ (min b₀ (1/16)),c,by positivity,hc,?_⟩
  intro b hb
  have hb' := hb.1
  obtain ⟨hb₁',hbb,hb16⟩ := (show b ≤ b₁ ∧ b ≤ b₀ ∧ b ≤ 1/16 by
    simpa only [le_min_iff] using hb.2)
  have hb8 : b ∈ Set.Ioc (0:ℝ) (1/8) := ⟨hb',hbb.trans hb₈⟩
  let w := max 24 (max C₁ (1/b))
  have hw : 24 ≤ w := le_max_left _ _
  have hw1 : 1 ≤ w := by linarith only [hw]
  have hw0 := zero_lt_one.trans_le hw1
  have hlead := hwant b ⟨hb',hb₁'⟩ w ((le_max_right _ _).trans (le_max_right _ _))
  let ζ := (1/100)/w
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hζw : ζ*w ≤ 1/100 := (div_mul_cancel₀ _ hw0.ne').le
  have hρg : 0 < ς*ζ := mul_pos hς hζ
  have hρg' : ς*ζ ≤ 1/2 := (mul_le_of_le_one_left hζ.le hς'.le).trans
    (by unfold ζ; rw [div_le_iff₀ hw0]; linarith only [hw])
  obtain ⟨ηg,hηg,hgt⟩ := hcmp ⟨hb',hb16⟩ hw hς hς' hpath hshell hζ hζw
  obtain ⟨ρ,ηo,hρ,hρ',hηo,hot⟩ := hwidth w ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨ηT,hηT,hbt⟩ := hbud b hb' hbb
  let η := min (min ηT ηg) (min ηo (b/2))
  have hη : 0 < η := by unfold η; positivity
  have hηb : 2*η ≤ b := by linarith only [show η ≤ b/2 from
    (min_le_right _ _).trans (min_le_right _ _)]
  obtain ⟨c₀,S₀,hc₀',_,hbt'⟩ := hbt η w hη ((min_le_left _ _).trans (min_le_left _ _)) hw1
  obtain ⟨cg,eg,tg,hcg,heg,htg,hgc⟩ := hgt (C₂ := C₂) (zero_le_one.trans h₂) hη
    ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨Cw,hcw,hoc⟩ := hot η hη ((min_le_right _ _).trans (min_le_left _ _))
  have hwc : 0 ≤ Cw := le_trans (by positivity) hcw
  let k₀ := max 1 (meshTail D D' C₀ C₂ ς ζ w η C₁ Cw)
  let γ := earningRate cT c₀
  have hγ : 0 < γ := earning_pos hcT hc₀'
  refine ⟨k₀,γ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),hγ,?_⟩
  intro M hM
  refine ⟨max ρ (ς*ζ),⟨lt_max_of_lt_left hρ,max_le hρ' hρg'⟩,?_⟩
  intro c₅ _
  let a := interface .d3 b 1 c
  have ha : 0 < a := interface_positive hb' hc one_pos
  have hρ₀ := Sec1.rhoStarConst_pos .d3
  have hL := label_penalty_pos hb'
  let δ₁ := min b (1/(220*labelPenalty b))
  have hd₁ : 0 < δ₁ := by unfold δ₁; positivity
  have hd₁' : 220*labelPenalty b*δ₁ ≤ 1 :=
    (le_div_iff₀' (by positivity : 0 < 220*labelPenalty b)).mp (min_le_right _ _)
  have hcf : 0 < collarFactor .d3 M := by
    have hm : 0 < M := by omega
    unfold collarFactor; positivity
  let δ₂ := a / (γ*collarFactor .d3 M)
  have hd₂ : 0 < δ₂ := by unfold δ₂; positivity
  have hd₂' : γ*δ₂*collarFactor .d3 M ≤ a := by unfold δ₂; field_simp; exact le_rfl
  filter_upwards [eventually_ge_atTop S₀,eventually_ge_atTop cg,eventually_ge_atTop Cw,
    eventually_ge_atTop (166500*cT*cp*hotFactor C C₂),
    eventually_ge_atTop (4*cubicWall Cr*activeFactor .d3 M/a)] with S hs₀ hsg hsw hshot hswall
  have hs1 : 1 ≤ S := by linarith only [hcg,hsg,hw]
  have hwall := (div_le_iff₀' ha).mp hswall
  let V := 4 * Exterior.redVolume Cr * activeFactor .d3 M
  have hV : 0 < V := by
    have := Sec1.kappaConst_pos .d3
    unfold V Exterior.redVolume activeFactor
    positivity
  let δ := min (1/2) (a/(V*(S+1)))
  have hspos := zero_lt_one.trans_le hs1
  have hd : 0 < δ := by unfold δ; positivity
  have hdhalf : δ ≤ 1/2 := min_le_left _ _
  have hdV : V*δ*(S+1) ≤ a := by
    rw [mul_right_comm,← le_div_iff₀' (by positivity : 0 < V*(S+1))]
    exact min_le_right _ _
  obtain ⟨e,he,he1,hsl⟩ := Exterior.choose_slack Cr hII hd
  obtain ⟨δ',hd',hde,n,hn,hfixN⟩ := hshift e he
  let τ := min tg e
  have hτ := lt_min htg he
  obtain ⟨Ro,hRo,hrep⟩ := hoc (S+1) (by linarith) (δ/4) (by positivity)
  obtain ⟨hpass,hslow,hs_top,hstop,hpow,hμ,_⟩ := hs n hn
  let μ := fun R => Balanced.balancedMu .d3 R n (s n R)
  have hRo0 := zero_lt_one.trans_le hRo
  have hsen : ∀ᶠ R : ℝ in atTop, Ro ≤ (s n R:ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt Ro
    filter_upwards [hs_top.eventually_ge_atTop j] with R h
    exact hj.le.trans (Nat.cast_le.mpr h)
  refine ⟨δ'/2,eg,by positivity,heg,?_⟩
  have hR := radii .d3
  filter_upwards [hbr,hgc hτ (min_le_left tg e),
    hR.eventually_ge_atTop Rm,hR.eventually_ge_atTop Ro,hR.eventually hsen,
    hR.eventually (hstop.eventually (gt_mem_nhds (one_div_pos.mpr hRo0))),
    hR.eventually (mesh_lengths hw),hR.eventually (hbt' n hn),
    hR.eventually (hfixN _ hpass hslow hs_top hstop hpow),hR.eventually (Exterior.slow_window hslow),
    hR.eventually (Exterior.aligned_eventually hw0 hρ (S+1)),
    hR.eventually (Exterior.root_grows.eventually_ge_atTop (2*(S+1))),
    hR.eventually (Metric.tendsto_nhds.mp hμ _ (half_pos hd')),
    hR.eventually (Exterior.eventual_tests (hsl δ' τ hd' hde hτ (min_le_right _ _))),
    hR.eventually (Flex.readBondConst_le_readings .d3 τ),
    hR.eventually (Exterior.loss_eventual C₃ C₄ (C₂+1) τ (S+1) w η hd₁ hd₂),
    hR.eventually_ge_atTop (1/ρ),hR.eventually_ge_atTop (1/(ς*ζ)),
    hR.eventually_ge_atTop (2*(314928*collarFactor .d3 (M-1))/a),
    eventually_ge_atTop (128*a/rhoStarConst .d3),
    eventually_ge_atTop (32*cT*cp*labelPenalty b/rhoStarConst .d3)]
    with U hbrU hgeoU hrm hro hlen hstopR hphys hbudget hfix hslowR hK hroot hmu htest
      hbond hloss hp₁ hp₂ hface hmass hdbl
  intro ε heps Z H hreg hu k x hx
  let R := polaronR .d3 U
  have hr : 0 < R := polaronR_pos .d3 hu
  have hr1 : 1 ≤ R := hRm.trans hrm
  have hsN : 1 ≤ s n R := by exact_mod_cast hRo.trans hlen
  let W : Window := ⟨n,s n R,hn,hsN,alpha0,by linarith only [ha2],hα1,1/16,by norm_num,by norm_num⟩
  have hbal : balanced .d3 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d3 hr n _
  have hwstop : (W.stop:ℝ)/R ≤ 1/Ro := le_of_lt hstopR
  rw [Real.dist_eq] at hmu
  have hclose : |H.m - R^2*μ R| ≤ δ' := by
    have hsmall : |R^2 * μ R - kappaConst .d3| < δ'/2 := hmu
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hreg.slope,abs_lt.mp hsmall]
  have hμb : |R^2 * μ R| ≤ kappaConst .d3 + 1 := by
    have hsmall : |R^2 * μ R - kappaConst .d3| < δ'/2 := hmu
    rw [abs_le]
    constructor <;> linarith only [abs_lt.mp hsmall,hde,he1,Sec1.kappaConst_pos .d3]
  let y := x/6
  have hy : 0 < y := by unfold y; positivity
  refine all_sides (M := M) (k := k) (S := S) (ρ := max ρ (ς*ζ)) hu
    (fun L _ G => G.AtRadius H ε c c₅ x (priceTarget .d3 b c) k₀ γ hu) ?_
  intro q hq hp
  have h1000 := (hcg.trans hsg).trans hq.1
  have hp' := hp.mono hr.le (le_max_left _ _) ((div_le_iff₀' hρ).mp hp₁)
  have hpg := hp.mono hr.le (le_max_right _ _) ((div_le_iff₀' hρg).mp hp₂)
  have hslo : 1 ≤ (q:ℝ)/R := hs1.trans hq.1
  have hRq : R ≤ (q:ℝ) := by simpa using (le_div_iff₀ hr).mp hslo
  have h42 : 42*w*R ≤ (q:ℝ) := (le_div_iff₀ hr).mp (by linarith only [h1000,hw])
  have hr2 : 2 ≤ root R := by linarith only [hroot,hs1]
  have hr' : 1 ≤ root R := by linarith
  have hbds := Exterior.length_bounds (s := W.s) hr hr' hslowR.1 hRq
  have hg := Exterior.geometry hr1 hw1 hr2 hroot h1000 hq.2 hbds
  have hq2 : 2 ≤ q := by have := hg.fine; have := hg.pos; omega
  let _ : NeZero (readings R) := ⟨by have := hg.read; omega⟩
  have hst : W.stop ≤ q := by
    have hl := hwstop.trans (one_div_le_one_div_of_le zero_lt_one hRo)
    rw [div_one] at hl
    exact_mod_cast ((div_le_iff₀ hr).mp hl).trans (by simpa using hRq : 1*R ≤ (q:ℝ))
  have hd1 : δ ≤ 1 := by linarith
  obtain ⟨hkin,hcost⟩ := Exterior.tests (W := W) hr hr' hCr hII hd' hτ hd1 hbds hμb htest.1 htest.2
  obtain ⟨hl₁,hl₂⟩ := Exterior.loss_small hC₃ hC₄ (by linarith : 0 ≤ C₂+1) hτ hη hw0
    hr hr' hq.2 hbds hloss
  have hcompare := hgeoU ε heps Z hreg.bounds H q hq2 (hsg.trans hq.1) hpg hphys.1 hphys.2 hg (y+y) (add_pos hy hy)
  have hcut := hrep R hro q hq2 hp' ⟨hsw.trans hq.1,hq.2⟩ W rfl rfl hlen hwstop
    (μ R) (Balanced.balancedMu_pos .d3 hr _ _) hbal y hy
  have hbr' := hbrU hu W (C := Cref) (ς := ς) (ζ := ζ) (η := η)
    hreg ha hw0 hg ha2 hst hslowR.2 hd hd1 hd' (hde.trans he1) hτ (hbond δ' hd') (add_pos hy hy)
    hII hclose hkin hcost
  filter_upwards [hbudget (μ R) W rfl rfl hα hbal q (by omega) (hs₀.trans hq.1) y hy,
    hfix W rfl rfl rfl rfl q hRq,hcompare,hcut,hbr',hreg.bounds.2.2,
    eventually_ge_atTop (20*(2*Exterior.side R+2))]
    with L hbudL hfx hcmpL hreplace hbound hZ hsize
  intro inst hev hdiv G heq hM'
  subst q
  obtain ⟨K,hk,hk0⟩ := hK (by linarith only [h1000,hw] : w ≤ (G.q:ℝ)/R) hq.2 hp' hdiv
  obtain ⟨p,hp'c⟩ := WeakExchange.Geometry.exists_validCellParams hg.pos (by omega : 17*Exterior.side R ≤ L)
  have hpC := validCellParams_iff_cellParams.mp hp'c
  have hwidth' : G.scale U 0 ∈ Set.Icc S (S+1) := by rwa [G.scale_base]
  have hrates := G.gains_small hu hr1 hb8 hcT hcp h₂ hC.le hd₁' (by rw [hM']; exact hd₂')
    (hs1.trans hwidth'.1) (hshot.trans hwidth'.1) ((div_le_iff₀' hρ₀).mp hdbl)
  have hme := hgain (c₅ := c₅) (C₀ := C₀) (Cref := Cref) (ς := ς) (ζ := ζ)
    (μ := μ R) (k := k₀) G W hu hτ hq2 hpC K hrm hsize hw1 h42 hg hb8 hη hηb
    (zero_le_one.trans h₁) h₂ hwc hcT hcp hc₀' (by positivity : 0 ≤ δ/4) hd.le hdhalf
    (mul_le_of_le_one_left (by positivity) (sub_le_self _ hd.le)) hy.le hy.le hd₁.le
    (min_le_left _ _) hd₂.le hrates hlead (le_max_right _ _) hl₁ hl₂
    (hreplace hev hdiv K hk hk0 p hpC hg.fine) ⟨_,hbudL K G.grid hk0 C₂ hthr Unit⟩
  have hallow : CubicAllowance G.M a R U (contourPrice Cr R (μ R) δ G.q (Exterior.side R)) (G.scale U 0) := by
    rw [G.scale_base,hM']
    exact cubic_allowance hCr ha ((div_le_iff₀' hρ₀).mp hmass) ((div_le_iff₀' ha).mp hface)
      hs1 hq hg.mesh hwall hd hμb hdV
  rw [show x = 3*(y+y) by unfold y; ring]
  refine G.radius_of_mesh hev hu hw0 hτ hq2 hpC hg.fine hg.surface K hk hk0 ?_ hme
  intro ω mesh
  exact @hbound inst mesh G rfl (hZ hev) (@hfx inst mesh hev hdiv) hallow hq2 (hcmpL hev hdiv)

end ExactHubbard.Layout
