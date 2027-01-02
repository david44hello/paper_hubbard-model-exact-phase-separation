-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.RegisterLoss
public import ExactHubbard.MeanDefect
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Coherent
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys
open scoped InnerProductSpace Classical

open HubbardSurface
open WeakExchange.Flex
open MeasureTheory HubbardDoping HubbardDoping.Spin HubbardDoping.Body
open scoped Matrix ComplexConjugate

variable {d : Dim} {L l : ℕ} [NeZero L] {ι : Type} [Fintype ι]

open HubbardCoexistence.Phys.Plaquette
open CellSurface GluePrice GlueAverage
open Exterior (root readings)
open Absorb (torus_cube_budgets_with)
open GlueAverage.Defect (choose_delta totalCap settle)

set_option maxHeartbeats 1200000 in
/-- The torus is read everywhere. The smallness threshold for the cell
tolerance precedes the collar width. The requested defect per volume may
be chosen after the lower bound on the grid width. -/
theorem family_bad_eventually {α : ℝ} (hα : 1-thetaVal .d3 ≤ α) (hα1 : α ≤ 1)
    (hfixed : Flex.FixedAtRatio α) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ {b w η : ℝ}, 0 < b → b < 1/8 → 8 ≤ w → 0 < η → η ≤ η₀ →
    ∃ S₀ : ℝ, 1000*w ≤ S₀ ∧ ∀ ε : ℝ, 0 < ε →
    ∃ δ τ₀ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ᶠ R : ℝ in atTop, ∀ {J : ℝ}, 0 < J → R = polaronR .d3 (4/J) →
      ∀ q : ℕ, S₀ ≤ (q:ℝ)/R → Exterior.Geometry R w q (Exterior.side R) (readings R) →
      ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] [NeZero (readings R)] [Mesh], IsEvenTorusSize L →
      ∀ (_D : Grid .d3 L q) (K : Cells .d3 L R w), K.offset = 0 →
      ∀ {ι : Type} [Fintype ι] (f : TJConf (Sites .d3 L) → EuclideanSpace ℂ ι), nsq f = 1 →
      let V := vol .d3 R (Finset.univ : Region .d3 L)
      occupation .d3 Finset.univ f ≤ rhoStarConst .d3 * V →
      surfaceEnergy .d3 R (kappaConst .d3) Finset.univ f ≤ δ*V →
      mixBad (Exterior.side R) K τ η (coord f) Finset.univ ≤ ε*V := by
  have ha : 1/2 ≤ α := by norm_num [thetaVal] at hα; linarith
  obtain ⟨test,hsch⟩ := Flex.schedule_of_ratio hfixed
  obtain ⟨C₂,c,b₀,cp,_,hc,hb₀,_,_,s,hs,hbud⟩ := torus_cube_budgets_with .d3 test
  obtain ⟨η₀,hη₀,hbase⟩ := hbud b₀ hb₀ le_rfl
  refine ⟨η₀,hη₀,?_⟩
  intro b w η hb hb8 hw hη hη'
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  obtain ⟨c₀,S,hc₀,_,hh⟩ := hbase η w hη hη' hw1
  refine ⟨max (1000*w) S,le_max_left _ _,?_⟩
  intro ε he
  obtain ⟨C,hC,hred⟩ := family_reduction
  obtain ⟨δ,hδ,hδ',hsettle⟩ := choose_delta hC (by positivity : 0 < c*c₀/2) he
  obtain ⟨CII,hII,hschedule⟩ := hsch
  obtain ⟨e,he0,he1,hslack⟩ := Exterior.choose_slack C hII hδ
  obtain ⟨δ',hd,hde,n,hn,hfix⟩ := hschedule e he0
  refine ⟨δ,e,hδ,hδ',he0,?_⟩
  intro τ ht ht'
  obtain ⟨hpass,hslow,hstop,hsz,hpow,hμ,_⟩ := hs n hn
  have hd1 := hde.trans he1
  let μ := fun R => Balanced.balancedMu .d3 R n (s n R)
  filter_upwards [eventually_ge_atTop (1:ℝ),Exterior.root_grows.eventually_ge_atTop 1,
    Exterior.slow_window hslow,(Metric.tendsto_nhds.mp hμ _ hd),
    Exterior.eventual_tests (hslack δ' τ hd hde ht ht'),family_loss_small hw0 hη ht hδ,
    hh n hn,hfix _ hpass hslow hstop hsz hpow,hstop.eventually_ge_atTop 1,
    readBondConst_le_readings .d3 τ]
    with R hR hroot hslowR hμR htest hloss hbudget hfx hs1 hbond
  intro J hJ hr q hq hgeo
  rw [Real.dist_eq] at hμR
  have hclose : |kappaConst .d3 - R^2 * μ R| ≤ δ' := by rw [abs_sub_comm]; exact hμR.le
  have hμb : |R^2 * μ R| ≤ kappaConst .d3 + 1 := by
    rw [abs_le]; constructor <;> linarith [abs_lt.mp hμR,Sec1.kappaConst_pos .d3]
  have hR0 := zero_lt_one.trans_le hR
  have hwidth := (le_max_left _ _).trans hq
  have hrq : R ≤ (q:ℝ) := by
    simpa using (le_div_iff₀ hR0).mp (by linarith : 1 ≤ (q:ℝ)/R)
  have hq0 := Nat.cast_pos.mp (hR0.trans_le hrq)
  let W : Window := ⟨n,s n R,hn,hs1,α,by linarith,hα1,1/16,by norm_num,by norm_num⟩
  have hbds := Exterior.length_bounds (s := W.s) hR0 hroot hslowR.1 hrq
  have hbal : balanced .d3 R (μ R) W.n W.s := Balanced.balanced_balancedMu .d3 hR0 n _
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨hkin,hcost⟩ := Exterior.tests hR0 hroot hC hII hd ht hδ1 hbds hμb htest.1 htest.2
  have hloop : (loopLen 3 (2*Exterior.side R):ℝ) ≤ q := by
    linarith only [hgeo.loop, mul_pos (show (0:ℝ) < 21*w by positivity) hR0]
  let _ : NeZero (readings R) := ⟨by have := hgeo.read; omega⟩
  have hout := hred W ha hgeo.read hgeo.pos (by have := hgeo.fine; omega) hloop hJ hr
    hslowR.2 hδ hδ1 hd hd1 ht (hbond δ' hd) hδ hII hclose hμb hkin hcost
  filter_upwards [hout,hbudget (μ R) W rfl rfl hα hbal q hq0 ((le_max_right _ _).trans hq) δ hδ,
    hfx W rfl rfl rfl rfl q hrq,eventually_ge_atTop (20*(2*Exterior.side R+2))]
    with L hredL hbudL hfxL hL
  intro _ _ _ hev D K hK ι inst f hn' V ho hf
  have hu := hredL D (hfxL hev D.divides) f hn' ho
  have htotal := total_bound_vector hev hR0 hn' ho
    (hf.trans (mul_le_of_le_one_left (volume_pos .d3 L hR0).le hδ1))
  have hl := hloss hbds hgeo.read hgeo.pos hL f htotal
  have hB := hbudL K D hK _ le_rfl Unit
  have hbad := mix_bad_le hR hw (by linarith only [hw,hwidth]) hc hc₀ hδ hδ' hδ hB
    hη ht (Exterior.side R) (coord f) ((sum_mass f).trans hn')
  rw [mul_assoc (c*c₀/2)] at hbad
  exact settle (volume_pos .d3 L hR0).le (by positivity : 0 < c*c₀/2) hsettle hf hl hu hbad

end ExactHubbard.Coherent
