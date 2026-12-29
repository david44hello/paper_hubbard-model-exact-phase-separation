-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.LinearEstimate
public import ExactHubbard.Slope
public import ExactHubbard.Stability
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Leaf
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

variable {b C₀ U ζ : ℝ}

def CostControl (Z : Interaction d) (U C₀ ε : ℝ) :=
  ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], IsEvenTorusSize L → CostAt Z U C₀ ε L

lemma support_pressure {Z : Interaction d} (hu : 0 < U) (H : Contacts Z U b)
    {x m : ℝ} (hs : supportLine (domain d U) H.E x m) :
    0 ≤ m*x - H.E x := by
  have hr := (pow_pos (polaronR_pos d hu) d.toNat).le
  have h := hs.2 0 ⟨neg_nonpos.mpr hr,hr⟩
  rw [Low.limit_zero hu H.limit] at h
  linarith only [h]

theorem contact_control (hC : 0 ≤ C₀) (hb : b ∈ Set.Ioc (0:ℝ) (1/16))
    (hz : 0 < ζ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ᶠ U : ℝ in atTop, ∀ ε ∈ Set.Icc (0:ℝ) ε₀,
      ∀ Z : Interaction d, CostControl Z U C₀ ε → ∀ H : Contacts Z U b,
      |H.m-kappaConst d| ≤ ζ ∧ |H.m'-kappaConst d| ≤ ζ ∧ 0 ≤ H.p ∧ H.p ≤ ζ := by
  have hr := Sec1.rhoStarConst_pos d
  have hd := (Sec1.rhoStar_lt_one d).le
  have hb₁ := hb.1
  have hlo : 0 < lower d b := mul_pos hb.1 hr
  have hhi : upper d b ≤ rhoStarConst d :=
    mul_le_of_le_one_left hr.le (by linarith only [hb.1])
  have hlt : lower d b < upper d b := mul_lt_mul_of_pos_right (by linarith only [hb.2]) hr
  let η := ζ * (8*b) / 3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨ε₁,h₁,low⟩ := linear_estimate hC hlo (hlt.le.trans hhi) hη
  obtain ⟨ε₂,h₂,high⟩ := linear_estimate hC (hlo.trans hlt) hhi hη
  obtain ⟨ε₃,h₃,edge⟩ := linear_estimate hC hr le_rfl hη
  refine ⟨min (min ε₁ ε₂) ε₃,lt_min (lt_min h₁ h₂) h₃,?_⟩
  filter_upwards [low,high,edge,critical_eventually d,eventually_gt_atTop (0:ℝ)]
    with U hl hh he hcrit hu
  intro ε hε Z hco H
  have hle := hε.2.trans (min_le_left _ _)
  have hL := hl ε ⟨hε.1,hle.trans (min_le_left _ _)⟩ Z hco H.a₀ _ H.limit
  have hH := hh ε ⟨hε.1,hle.trans (min_le_right _ _)⟩ Z hco H.a₀ _ H.limit
  have hE := he ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩ Z hco H.a₀ _ H.limit
  have hP := support_pressure hu H H.right
  have hρ : rhoStarConst d ∈ domain d U := by
    have hv := pow_pos (polaronR_pos d hu) d.toNat
    exact ⟨(neg_nonpos.mpr hv.le).trans hr.le,by
      rw [← scaling d hu]; exact mul_le_of_le_one_left hv.le hcrit.2⟩
  have h := scaled_chords (m := H.m) (show 0 < 8*b by positivity)
    (by linarith only [hb.2]) hr hd (x := upper d b) (by rfl) hη
    (K := kappaConst d) (e₀ := H.E (upper d b)) (e₁ := H.E (rhoStarConst d))
    (by linarith only [(abs_le.mp hH).1]) (by linarith only [(abs_le.mp hE).2])
    hP (H.right.2 _ hρ)
  have heq : 3*η/(8*b) = ζ := by unfold η; field_simp
  rw [heq] at h
  have hm : kappaConst d-η ≤ H.m' := by
    apply le_of_mul_le_mul_right _ hlo
    linarith only [(abs_le.mp hL).1,support_pressure hu H H.left]
  have ht : η ≤ ζ := by
    unfold η
    linarith only [mul_le_mul_of_nonneg_left hb.2 hz.le,hz]
  exact ⟨h.1,abs_le.mpr ⟨by linarith only [hm,ht],
    by linarith only [(abs_le.mp h.1).2,Contacts.ordered (H := H) hb]⟩,hP,h.2⟩

end ExactHubbard.Leaf
