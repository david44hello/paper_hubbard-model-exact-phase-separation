-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.ChainProof
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Space
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

/-- The fixed constants precede the side and the accuracy. The rounded
period q may depend on U. -/
structure Setup (d : Dim) (ν : ℝ) where
  C : ℝ
  b : ℝ
  c : ℝ
  c₅ : ℝ
  D : ℝ
  S : ℝ
  ρ : ℝ
  M : ℕ
  hC : 0 < C
  hb : b ∈ Set.Ioc (0:ℝ) (1/16)
  hν : b ≤ ν/16
  hc : 0 < c
  hD : 0 < D
  hs : 4 ≤ S
  hM : 20 ≤ M
  hroom : (M:ℝ)+2 ≤ S

variable {ν U : ℝ}

def Aggregate (P : Setup d ν) (Z : Interaction d) (H : Contacts Z U P.b) :=
  ∀ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    ∀ G : Layout d L, G.Canonical → G.Suitable U P.S P.ρ P.M k →
      G.AllBound H P.c P.c₅ (Layout.fixedLoss P.D (G.scale U k)) δ

structure Plan (P : Setup d ν) (U : ℝ) where
  q : ℕ
  Z : Interaction d
  H : Contacts Z U P.b
  Y : Rotations d
  hu : 16 ≤ U
  hR : 1 ≤ polaronR d U
  hcrit : critical d U ∈ Set.Ioc (0:ℝ) 1
  hq : 0 < q
  hper : CorrectPeriod (polaronR d U) P.ρ q
  hbase : (q:ℝ) / polaronR d U ∈ Set.Icc P.S (P.S+1)
  control : ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L →
    RotationControl (d := d) (Y L) U P.C
  realizes : Realizes Y (unperturbed d) Z U
  aggregate : Aggregate P Z H
  zero : H.slopeCost = 0

theorem select (hl : CutoffLeaf d) (hν : 0 < ν) :
    ∃ P : Setup d ν, ∀ᶠ U : ℝ in atTop, Nonempty (Plan P U) := by
  obtain ⟨C₀,C,hC₀,hC,K,_,rotation⟩ := lemma_2_1_proved d
  obtain ⟨bl,c,hbl,hc,leaf⟩ := hl C₀ hC₀
  obtain ⟨D,hD,chain⟩ := Layout.chain_uniform d C₀ hC₀
  let b := min (min (ν/16) (1/16)) bl
  have hbp : 0 < b := lt_min (lt_min (by positivity) (by norm_num)) hbl
  have hb : b ∈ Set.Ioc (0:ℝ) (1/16) := ⟨hbp,(min_le_left _ _).trans (min_le_right _ _)⟩
  have hν' : b ≤ ν/16 := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨M,hM,ρ,hρ,hS⟩ := leaf b ⟨hbp,min_le_right _ _⟩
  let c₄ := c * b ^ ((d.toReal-1)/d.toReal) / 4
  obtain ⟨c',hc',hcS⟩ := chain b ⟨hbp,hb.2.trans (by norm_num)⟩ M hM c₄
    (by unfold c₄; positivity)
  let c₅ := min c' 1
  have h₅ : c₅ ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_min hc' zero_lt_one,min_le_right _ _⟩
  obtain ⟨S,hA,⟨ε₀,hε,hU⟩,hT,hs,hroom⟩ :=
    ((hcS c₅ ⟨h₅.1,min_le_left _ _⟩).and ((hS c₅ h₅).and
      ((sector_tests d C₀ hC₀ b hb M hM ρ hρ c₅ h₅).and
        ((eventually_ge_atTop (4:ℝ)).and (eventually_ge_atTop ((M:ℝ)+2)))))).exists
  let P : Setup d ν := ⟨C,b,c,c₅,D,S,ρ,M,hC,hb,hν',hc,hD,hs,hM,hroom⟩
  have hs' : 1 ≤ S := by linarith
  have hz := zSmall.const_mul C
  rw [mul_zero] at hz
  refine ⟨P,?_⟩
  filter_upwards [hA,hU,hT,rotation,eventually_ge_atTop (16:ℝ),critical_eventually d,
    (Layout.radii d).eventually_ge_atTop 1,cell_period d hρ hs' zero_lt_one hs',
    hz.eventually (gt_mem_nhds (lt_min hε zero_lt_one))] with
    U hch hlf htest hrot hu hcrit hR hcell hz'
  have hup : 0 < U := by linarith
  obtain ⟨Y,hY,hZ⟩ := hrot
  obtain ⟨Z,hbound,hreal⟩ := hZ 1 le_rfl 0 le_rfl (unperturbed d)
    (allowed_unperturbed d _ (by simp))
  let ε := C * (Real.log U)^4 / U + K 1 * 0
  have he : ε ∈ Set.Icc (0:ℝ) (min ε₀ 1) := by
    unfold ε
    rw [mul_zero,add_zero,mul_div_assoc]
    exact ⟨by positivity,le_of_lt hz'⟩
  have h₁ : ε ∈ Set.Icc (0:ℝ) 1 := ⟨he.1,he.2.trans (min_le_right _ _)⟩
  obtain ⟨a₀,E,hlim,hcv⟩ := thermodynamic_limit hup hC₀ h₁.1 hbound
  obtain ⟨H⟩ := contacts_exist hb hup hcrit.2 hlim hcv
  have hagg : Aggregate (U := U) P Z H := by
    intro k δ hd
    filter_upwards [hbound.2.2,hlf ε ⟨he.1,he.2.trans (min_le_left _ _)⟩ Z hbound H k δ hd]
      with L hL hleaf
    intro inst hl G hg hgood
    have hstep := hch ε h₁ Z L hl.2 (hL hl) G hg hgood.1 hgood.2.2.1 hgood.2.2.2.1
    rw [hgood.2.1] at hstep
    exact G.aggregate H (hleaf hl G hg hgood) (hstep _ _)
  obtain ⟨q,hq,hper,hbase,_⟩ := hcell
  have hz₀ := H.cost_zero (a := fun _ _ ℓ => Layout.fixedLoss D ℓ) hup hs' hb hc
    (htest ε h₁ Z hbound H)
    (fun _ hs'' => Layout.fast_exp (by positivity : 0 < 3*D)
      ((by linarith : 2 ≤ S).trans hs''.1)) hagg
  exact ⟨⟨q,Z,H,Y,hu,hR,hcrit,hq,hper,hbase,hY,hreal,hagg,hz₀⟩⟩

end ExactHubbard.Space
