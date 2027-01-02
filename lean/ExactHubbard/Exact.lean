-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.Slope
public import ExactHubbard.Consequences
public import ExactHubbard.Ends
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU

open HubbardSurface
variable {d : Dim}

/-- Thermodynamic step proved in ThermoProof.lean for the *unprojected*, unbounded-range
interaction, with both signs of the charge allowed. -/
def Thermodynamics (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) 1,
    ∀ Z : Interaction d, Z.Bounds U C₀ ε →
    ∃ a₀ E, Z.Limit U a₀ E ∧ ConvexOn ℝ (domain d U) E

/-- Construction of the sector probes and their low-volume bound proved in Probes.lean.
All depths test the very same interaction. -/
def SectorTests (d : Dim) : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∀ b ∈ Set.Ioc (0:ℝ) (1/16),
    ∀ M : ℕ, 20 ≤ M → ∀ ρ ∈ Set.Ioc (0:ℝ) (1/2), ∀ c₅ ∈ Set.Ioc (0:ℝ) 1,
    ∀ᶠ S : ℝ in atTop, ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) 1,
    ∀ Z : Interaction d, Z.Bounds U C₀ ε → ∀ H : Contacts Z U b, H.Tests S ρ c₅ M

lemma support_interior {E : ℝ → ℝ} {a b x : ℝ}
    (hc : ConvexOn ℝ (Set.Icc a b) E) (hx : x ∈ Set.Ioo a b) :
    ∃ m, supportLine (Set.Icc a b) E x m := by
  have hi : x ∈ interior (Set.Icc a b) := by rwa [interior_Icc]
  refine ⟨derivWithin E (Set.Ioi x) x, Set.Ioo_subset_Icc_self hx, ?_⟩
  intro y hy
  rcases lt_trichotomy y x with h|rfl|h
  · have hs := (hc.slope_le_leftDeriv_of_mem_interior hy hi h).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp
  · have hs := hc.rightDeriv_le_slope_of_mem_interior hi hy h
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith

lemma contacts_exist {Z : Interaction d} {U b a₀ : ℝ} {E : ℝ → ℝ}
    (hb : b ∈ Set.Ioc (0:ℝ) (1/16)) (hu : 0 < U)
    (hc : critical d U ≤ 1)
    (he : Z.Limit U a₀ E) (hcv : ConvexOn ℝ (domain d U) E) :
    Nonempty (Contacts Z U b) := by
  have hr := Sec1.rhoStarConst_pos d
  have hR := pow_pos (HubbardSurface.polaronR_pos d hu) d.toNat
  have hx : rhoStarConst d ≤ polaronR d U ^ d.toNat :=
    (scaling d hu).symm.le.trans (mul_le_of_le_one_left hR.le hc)
  have hl : 0 < lower d b := mul_pos hb.1 hr
  have hm : lower d b < upper d b :=
    mul_lt_mul_of_pos_right (by linarith only [hb.2]) hr
  have hh : upper d b < polaronR d U ^ d.toNat :=
    lt_of_lt_of_le (mul_lt_of_lt_one_left hr (by linarith only [hb.1])) hx
  obtain ⟨m',hm'⟩ := support_interior hcv
    (show lower d b ∈ Set.Ioo _ _ from ⟨(neg_neg_of_pos hR).trans hl, hm.trans hh⟩)
  obtain ⟨m,hm₀⟩ := support_interior hcv
    (show upper d b ∈ Set.Ioo _ _ from ⟨(neg_neg_of_pos hR).trans (hl.trans hm), hh⟩)
  exact ⟨⟨a₀,E,m,m',he,hcv,hm',hm₀⟩⟩

theorem affine_of_cutoff (ha : CutoffAll d) (hl : Thermodynamics d) (ht : SectorTests d) :
    EffectiveAffinity d := by
  intro C₀ hc
  obtain ⟨b₀,c,hb,hc',steps⟩ := ha C₀ hc
  refine ⟨min b₀ (1/16),⟨lt_min hb (by norm_num),min_le_right _ _⟩,?_⟩
  intro b h
  have hb' : b ∈ Set.Ioc (0:ℝ) (1/16) := ⟨h.1,h.2.trans (min_le_right _ _)⟩
  obtain ⟨M,hM,c₅,h₅,ρ,hρ,a,hS⟩ := steps b ⟨h.1,h.2.trans (min_le_left _ _)⟩
  obtain ⟨S,⟨⟨hf,ε₀,he,hU⟩,hT⟩,hs⟩ :=
    ((hS.and (ht C₀ hc b hb' M hM ρ hρ c₅ h₅)).and (eventually_ge_atTop 1)).exists
  refine ⟨min ε₀ 1, lt_min he zero_lt_one, ?_⟩
  filter_upwards [hU,hT,hl C₀ hc,eventually_gt_atTop (0:ℝ),critical_eventually d]
    with U hA hB hE hp hcrit
  intro ε hε Z hZ
  have h1 : ε ∈ Set.Icc (0:ℝ) 1 := ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  obtain ⟨a₀,E,hlim,hcv⟩ := hE ε h1 Z hZ
  obtain ⟨H⟩ := contacts_exist hb' hp hcrit.2 hlim hcv
  have hz := H.cost_zero hp hs hb' hc' (hB ε h1 Z hZ H) hf
    (hA ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩ Z hZ H)
  exact ⟨H.a₀,H.E,H.limit,Contacts.line hb' hz⟩

theorem affine_of_all (ha : AllLaw d) (hl : Thermodynamics d) (ht : SectorTests d) :
    EffectiveAffinity d := by
  refine affine_of_cutoff ?_ hl ht
  intro C₀ hc
  obtain ⟨b,c,hb,hc',h⟩ := ha C₀ hc
  refine ⟨b,c,hb,hc',?_⟩
  intro x hx
  obtain ⟨M,hm,c₅,h₅,ρ,hρ,a,hS⟩ := h x hx
  refine ⟨M,hm,c₅,h₅,ρ,hρ,a,?_⟩
  filter_upwards [hS] with S h
  obtain ⟨hf,e,he,hU⟩ := h
  refine ⟨hf,e,he,?_⟩
  filter_upwards [hU] with U hu
  intro ε hε Z hZ H k δ hd
  filter_upwards [hu ε hε Z hZ H k δ hd] with L hL
  intro _ he G _
  exact hL he G

theorem proposition_9_2_of_all (h : proposition_9_1)
    (hl : ∀ d : Dim, Thermodynamics d) (ht : ∀ d : Dim, SectorTests d) :
    proposition_9_2 := fun d => affine_of_all (h d) (hl d) (ht d)

/-- Explicit remaining physical and combinatorial hypotheses in the
energy argument. No hypothesis is an axiom declaration. -/
theorem energy_conclusions (hr : lemma_2_1) (hc : proposition_5_3) (hleaf : proposition_8_1)
    (hl : ∀ d : Dim, Thermodynamics d) (ht : ∀ d : Dim, SectorTests d) :
    theorem_1_1 ∧ corollary_1_2 ∧ theorem_1_4 := by
  have ha := proposition_9_2_of_all (proposition_9_1_of_chain_leaf hc hleaf) hl ht
  have h := main_of_rotation hr ha
  exact ⟨h,corollary_of_main h,stable_of_rotation hr ha⟩

end ExactHubbard
