-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import ExactHubbard.PlanarProfile
public import ExactHubbard.PlanarTest
import Mathlib

@[expose] public section
noncomputable section
namespace ExactHubbard.Layout
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace Classical

open HubbardSurface
variable {d : Dim}

open Join Restore Coherent Leaf Absorb CellSurface Coherent.PlanarCost
open SquareTJ SquareTJ.Statements2D SquareTJ.PlanarZ
open WeakExchange.Outside (extProfile extNonVoidCubes cubeWeight weightedKinetic weightedOccupation)
variable {L n p p₁ l l₁ r : ℕ} [NeZero L] (G : Layout .d2 L) {s : G.Record}
    {U b c₅ m R μ ξ C C₂ w δ τ : ℝ} {g : TJConf (V .d2 L) → ℝ}
    {ψ : Vec .d2 L} {P : Recorded .d2 L n} {f : Ensemble .d2 L}
open SquareTJ.NoReadLaw2D SquareTJ.ReductionStep1_2D
variable [NeZero p] [NeZero p₁] {W : Window}
open FixedU.Marginal
variable {C₀ C₁ Cw a ε η x : ℝ} {Z : Interaction .d2} {H : Contacts Z U b}
    {K : Cells .d2 L (polaronR .d2 U) w}

variable {D : Cells .d2 L R w} {T : SpinTable .d2 L} {Y : Region .d2 L}
  {F : Heat.Family (Fin n) .d2 L}

lemma planar_price_point {u C₁ Cw B H E v V : ℝ}
    (hu : 0 < u) (hw : 0 < w) (hc : 1 ≤ C₁) (hk : 0 ≤ Cw)
    (he : E ≤ 2*(B*b*u^2 + H*V)) (hv : v ≤ 2*a) :
    (C₁/w+C₁*(12*b)+1/w)*u + C₁/u * E + Cw/u * v ≤
      2*C₁/w*u + 2*C₁/u * ((B+6)*b*u^2 + H*V) + 2*Cw/u*a := by
  have hx : 1/w*u ≤ C₁/w*u :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hw.le) hu.le
  have he' := mul_le_mul_of_nonneg_left he (div_nonneg (zero_le_one.trans hc) hu.le)
  have hv' := mul_le_mul_of_nonneg_left hv (div_nonneg hk hu.le)
  have ht : 2*C₁/u*(6*b*u^2) = C₁*(12*b)*u := by field_simp; ring
  simp only [div_eq_mul_inv] at hx he' hv' ht ⊢
  linarith only [hx,he',hv',ht]

lemma planar_fee_cap {a : Sites .d2 L}
    (hR : 0 < R) (hT : Sample T p p₁ l l₁ G.q F Y D W μ δ τ η) (C₂ : ℝ) :
    let e := familyExcess p₁ l₁ G.q W R F
    let β := planeBeta T D η G.q
    let z := G.planeProfile D W η C₂ F (β+e) T Y
    min (PlanarCost.gamma p p₁ l l₁ G.q W D τ η C₂ F a) (((G.q:ℝ)/R)^2) ≤ 2*z a := by
  intro e β z
  have he : 0 ≤ e a := familyExcess_nonneg ..
  have hm : 0 ≤ max 0 (Heat.fiveEnergy .d2 R G.q F a - C₂ * ((G.q:ℝ)/R)^2) := le_max_left _ _
  have hv : PlanarCost.gamma p p₁ l l₁ G.q W D τ η C₂ F a ≤ 2*G.planePhysicalFee R C₂ F (β+e) a := by
    rw [PlanarCost.gamma,familyFive_eq,planePhysicalFee,Pi.add_apply]
    unfold Heat.fiveEnergy at hm ⊢
    have hh : labelBad p l G.q D τ η F a ≤ 2*β a := hT.bad a
    unfold e at *
    linarith only [hh,hm,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (G.planar_profile_cap (D := D) (W := W) (η := η) (C₂ := C₂) (F := F)
      (T := T) (Y := Y) (β := β+e) hR a) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact le_min ((min_le_left _ _).trans hv) ((min_le_right _ _).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)))

end ExactHubbard.Layout
